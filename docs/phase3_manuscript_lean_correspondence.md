# Phase III manuscript / Lean correspondence

**BLOCKED — final protected-reference preservation failed.** `vant-hunts/MECHANISM.md` changed during this closure run: approved SHA-256 `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c`, observed SHA-256 `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995`. Its original 17,975-line prefix remains byte-identical to the approved file; 75 lines were appended (18,050 total), with observed modification time 2026-10-15 21:23:04 UTC. The agent did not write that tree. The other five designated reference hashes, all 3,404 accepted project files, HEAD, index and old tags remain unchanged. Fresh mathematical audits passed, but archival preparation must stop pending human reconciliation of the new whole-file reference version. The new hash is not adopted as an approved baseline. No staging, commit, tag or push is authorised or performed.

This is a new closure assessment, not an edit to accepted reports or to the reference manuscripts. The corrected v2 bodies take precedence over the version-1 headings and superseded midpoint convention. Names below have prefix `TurmiteLean.Phase3.` unless qualified otherwise. **KERNEL** means the exact accepted proof has been rechecked, including transitive dependencies; **PAPER** means a mathematical argument without a named accepted Lean theorem; **FINITE** means a recorded finite calculation not promoted to kernel evidence; **DEFERRED** means no formal claim here.

## 1. Source locations and conventions

Primary reference: `/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md`, §§12gj–12gn, lines 17611–17975. Actual referee paths are `vant-hunts/results/theory/referee3_report_2026-10-11.md`, `referee3_blind_derivation_2026-10-11.md`, `referee4_report_2026-10-11.md`, and `referee4_blind_derivation_2026-10-11.md`. All were inspected as text only. Their frozen SHA-256 values and all accepted specification/report hashes are recorded by the verification log/allowlist. No reference program was run.

Common unmarked frame: arbitrary configuration T, finite duplicate-free F, and `h : SegmentExtraction.Terminates T F`. The S-edge carrier remains fixed. A general current U needs `AgreeOutside T U F` only for geometric reconstruction; algebraic current permutations and routing/block relations do not assume it. V is the full switch, whose outside-F agreement is derived. Marked frame additionally supplies γ as an actual old native quotient class; STAR is the explicit condition that at least one of the two old arcs at every F-cell belongs to γ. It is not inferred from termination or dynamics. Each theorem's complete quantifiers and proposition-valued premises are printed in §5.

Finite helper propositions in example modules have their table/coverage/period premises printed explicitly; they are not automatically concrete physical certificates. Concrete applications discharge those premises using actual extracted matchings, tile tables and finite walks. A displayed `⋯` in Lean's printer abbreviates a proof term; it is not an omitted hypothesis or unproved result.

## 2. Reconciliation of the main manuscript claims

| Manuscript / referee claim | Exact formal coverage and hypotheses | Disposition |
|---|---|---|
| §12gj v2 S1/S1′, §12gm P1: finite reconstruction | Archived `Reconstruction.reconstructionBijection`, `componentOrbitPairBijection`; Phase II native reconstruction; h required for geometric segment extraction | KERNEL foundations; population Born/origin reading DEFERRED |
| P1 two full-Q classes; 2M native representation | Canonical entry-end interval permutation and native quotient; one entry/interval orbit per affected curve, two full-Q orbits per alternating component | KERNEL; P4 must restrict or pair Q orbits, R1 |
| §0/P3 entry/end and exit/start direction | Archived `Phase2.segment_successor_formula`, `Phase2.segment_successor_end`, `Phase2.segment_successor_start`; Phase III actual old incidence and final routing | KERNEL; right-to-left composition retained, R2 |
| P2 partial exchanges | Fixed full-F current carrier and actual selected configurations; independent current routing bridge requires outside-F agreement | KERNEL; degree-two contraction to a reduced-F skeleton remains PAPER/DEFERRED |
| P3 unified local physical rule | `oldVisitArcBijection`, `final_visit_routing`, `final_flanking_predecessor/successor` | KERNEL under weaker unmarked hypotheses |
| P4 generic interaction locality | `interaction_finest_common_invariant`, `interactionOrbitDecomposition`, individual/inverse factor invariance | KERNEL finite refinement; final-product-only invariance is weaker |
| P4 Γ pieces and intact companions | `gammaRestriction`, native `GammaPiece` quotient, `gammaPieceFullOrbitBijection`; Self-only rotation preserves ownership; non-Γ old rotation unchanged | KERNEL conditional marking; STAR only where exact types say so |
| P4 companion/site/piece hypergraph | `companionVisitSiteBijection`, `single_site_flanks_same_piece`, `pieceSiteComponentBijection`, `pieceAffectedCurveDecomposition` | KERNEL, with STAR for global comparison; no curve/component injection |
| Site rotation versus piece action | `companionSiteRotation`, `companionSlotRotation`, disjoint occupied carriers; `two_piece_not_descending` | KERNEL: companion sites/slots rotate, not piece vertices |
| Independent Ψ and Ψ=δ∘Θ | `gammaReturnPermutation`, `gamma_return_first_positive`, `gamma_return_factorisation`, inverse formula | KERNEL reviewed refinement, not a claim that manuscript already names this factorisation |
| Native Ψ/full/physical equivalence | `gamma_return_native_iff_final`, quotient inverse laws, `gammaReturnOrbitBijection`, `gammaReturnAffectedBijection` | KERNEL; relation defined independently, no arbitrary representative choice |
| P1/P3 compressed cell decoration | `ReturnArcSupport`, `GammaReturnSupport`, `gamma_return_departures_cover`, `gamma_return_support_iff_full`, `gamma_return_support_reconstruction` | KERNEL half-open departures, associated final local arcs retained |
| P1(ii) β-hat and P5 boxes | `gamma_return_box_exact/full/physical`, `gamma_return_box_two_endpoints`, explicit full-final/D3 quotient bijection and physical coherence | KERNEL exact integer cell boxes; arbitrary full-port either-orbit decoration is a related PAPER corollary, not a separately named API |
| P5 flanking comparator | `full_final_flanking_support/box`, `gamma_return_flanking_support/box`; raw L,J,R plus J's two site cells | KERNEL unmarked full-final version; companion interpretation adds STAR/non-Γ |
| S5′ whole-owner retention | `old_arc_owner_physical` gives ownership, not a whole support/box bridge; generic final bounds do not imply retention | General old-owner/intermediate geometry DEFERRED; direct C3 certificate KERNEL |
| P5 same-bin/promotion criterion | `scale_bin_exists_unique`, `bin_equal_iff_threshold`, `bin_promoted_iff_threshold`, dyadic instances and explicit flanking corollaries | KERNEL; inclusive nonempty diameter, thresholds and comparator explicit; R6–R8 |
| §12gn topology and q=1+s2−2j_D | Actual Self-only finite permutation does not assume every event splits | Paper/referee arguments and computations remain outside Lean topology; optional two-Self control not certified |
| Born/Lost/origin, E_k/A_k and scaling | No LLRR-selected marking/STAR or population bridges in accepted theorem types | DEFERRED; no scaling theorem |

The [issues register](phase3_reconciliation_issues.md) gives exact suggested wording and locations. R1, R6–R9 contain actual mathematical/notation corrections; R2–R5 and R10 clarify interfaces/scope. None is applied.

## 3. Physical counterexamples and status changes

C1 progressed from D5a FINITE/PAPER to actual first returns/extracted matching/two final curves in D5b.3, marked STAR/piece noninjectivity in D5b.4b, native Ψ noninjectivity in D5b.4c-b, and exact old/final boxes plus growth controls in D5b.5b. Its two curves share an attachment component; one output fails to contain old Γ support. The old K comparator grows strictly along its shorter coordinate while D remains 4. No whole-K retention is asserted for C1.

C3 progressed to KERNEL in D5b.5b: old E/W curves distinct, actual final curves joined, all four first returns proved, periods proved in both directions, whole K cell support retained, three listed new supporting cells present, and identical old K/final box `[-2,1]²`. This supplies a physical counterexample to attachment implying strict box growth. It does not claim equality of old/new physical arc identities from equality of cell sets.

Blank singleton retains complete old support while D increases 2→3 in the same bin. Two-piece I5 has empty raw support, sites (0,1),(0,2), distinct Γ flank pieces but one curve, β-plus `[-2,0]×[-1,2]` and final box `[-2,2]×[-1,3]`, D=4→5 in bin 2. Coincident cell coordinates do not merge arcs/classes. The three-site direction mutation, two-piece factor-order mutation and failed descent to pieces are KERNEL controls. All-empty raw support in the archived square still requires exchanged-cell contributions.

D5a C2's actual same-labelled-matchings/different-box construction remains FINITE/PAPER, as do the optional two-Self-site example and general chord-side realisation. The static positioned-point-box counterexample is a KERNEL arithmetic theorem, not a substitute legal-realisation/minimality theorem. Referee simulation sample counts remain reported external evidence, not re-executed tests or kernel universality claims.

## 4. Proof-family map

Every row below is a supporting formal refinement of the indicated claims, not a claim that each auxiliary independently proves an entire manuscript theorem.

| Module family | Milestone | Manuscript/referee support | Hypothesis family (individual exact type controls) |
|---|---|---|---|
| [LocalIncidence](../TurmiteLean/Phase3/LocalIncidence.lean) | D5b.1 | §12gm P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM 17880–17898 | T,F; h for intervals; no marking |
| [RoutingHypergraph](../TurmiteLean/Phase3/RoutingHypergraph.lean) | D5b.2 | §12gm P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM 17851–17877,17880–17898 | T,F,h,U; physical bridge adds outside-F agreement |
| [InteractionBlocks](../TurmiteLean/Phase3/InteractionBlocks.lean) | D5b.3 | §12gm P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM 17900–17917 | T,F,h,U, site selection; generic invariant-setoid premises explicit |
| [GammaStar](../TurmiteLean/Phase3/GammaStar.lean) | D5b.4b G1 | §12gm P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM 17880–17917 | T,F,h, supplied γ; STAR only where explicitly quantified |
| [GammaPieces](../TurmiteLean/Phase3/GammaPieces.lean) | D5b.4b G2 | §12gm P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM 17900–17922 | T,F,h,γ; no cut-only assumption; STAR only in exact type |
| [CompanionIncidence](../TurmiteLean/Phase3/CompanionIncidence.lean) | D5b.4b G3 | §12gm P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM 17880–17932 | T,F,h,γ, typed Single/CompanionSite; STAR only in exact type |
| [CompanionHypergraph](../TurmiteLean/Phase3/CompanionHypergraph.lean) | D5b.4b G4–G5 | §12gm P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM 17900–17917 | T,F,h,γ; independent incidence; STAR for the comparison/transfer |
| [GammaSlots](../TurmiteLean/Phase3/GammaSlots.lean) | D5b.4c-b R1 | §12gm P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM 17880–17917 | T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions |
| [GammaReturn](../TurmiteLean/Phase3/GammaReturn.lean) | D5b.4c-b R2 | §12gm P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM 17880–17898 | T,F,h,γ; STAR for return subtype maps; time bounds need no STAR |
| [GammaReturnFactorisation](../TurmiteLean/Phase3/GammaReturnFactorisation.lean) | D5b.4c-b R3 | §12gm P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM 17880–17917 | T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker |
| [GammaReturnOrbits](../TurmiteLean/Phase3/GammaReturnOrbits.lean) | D5b.4c-b R4 | §12gm P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM 17851–17864,17880–17917,17946–17949 | T,F,h,γ,STAR; independently defined native Ψ relation |
| [GammaReturnSupport](../TurmiteLean/Phase3/GammaReturnSupport.lean) | D5b.5b S1 | §12gm S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM 17645–17649,17851–17864,17946–17949 | Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR |
| [GammaReturnBoundingBox](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean) | D5b.5b S2 | §12gm P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM 17851–17864,17946–17949 | Step T,F,h,γ; compressed box W; finite-list coverage where explicit |
| [GammaFlankingBounds](../TurmiteLean/Phase3/GammaFlankingBounds.lean) | D5b.5b S3 | §12gm P5 local comparator β-plus; D5b.5a §7; MECHANISM 17923–17932 | Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit |
| [GammaGrowthBins](../TurmiteLean/Phase3/GammaGrowthBins.lean) | D5b.5b S4 | §12gm P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM 17923–17935 | Pure boxes/thresholds/comparator; flanking corollaries add W and membership |

## 5. Exhaustive theorem-by-theorem register — 801 exact kernel types

This appendix is generated from the freshly reverified `Phase3StatementChecks.txt`, checked byte/type-wise against the accepted final inventory. No theorem is inferred from its name alone. Each entry gives its actual source line, supporting manuscript location, distinction between core and example/helper, hypothesis category and complete kernel-printed type. Exact definitions/bijections are separately in the catalogue and all 1,543 generated-inclusive types remain in the unchanged accepted `Phase3AllConstantChecks.txt`.

<details>
<summary><code>piece_adjacent_symm</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:23](../TurmiteLean/Phase3/CompanionHypergraph.lean#L23). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_adjacent_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {P Q : TurmiteLean.Phase3.PieceVertex T F h γ},
  TurmiteLean.Phase3.PieceAdjacent T F h γ P Q → TurmiteLean.Phase3.PieceAdjacent T F h γ Q P
```

</details>

<details>
<summary><code>piece_connected_refl</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:31](../TurmiteLean/Phase3/CompanionHypergraph.lean#L31). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_connected_refl : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (P : TurmiteLean.Phase3.PieceVertex T F h γ), TurmiteLean.Phase3.PieceConnected T F h γ P P
```

</details>

<details>
<summary><code>piece_connected_trans</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:33](../TurmiteLean/Phase3/CompanionHypergraph.lean#L33). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_connected_trans : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {P Q R : TurmiteLean.Phase3.PieceVertex T F h γ},
  TurmiteLean.Phase3.PieceConnected T F h γ P Q →
    TurmiteLean.Phase3.PieceConnected T F h γ Q R → TurmiteLean.Phase3.PieceConnected T F h γ P R
```

</details>

<details>
<summary><code>piece_connected_symm</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:40](../TurmiteLean/Phase3/CompanionHypergraph.lean#L40). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_connected_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {P Q : TurmiteLean.Phase3.PieceVertex T F h γ},
  TurmiteLean.Phase3.PieceConnected T F h γ P Q → TurmiteLean.Phase3.PieceConnected T F h γ Q P
```

</details>

<details>
<summary><code>piece_component_eq_iff</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:56](../TurmiteLean/Phase3/CompanionHypergraph.lean#L56). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_component_eq_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (P Q : TurmiteLean.Phase3.PieceVertex T F h γ),
  TurmiteLean.Phase3.pieceComponent T F h γ P = TurmiteLean.Phase3.pieceComponent T F h γ Q ↔
    TurmiteLean.Phase3.PieceConnected T F h γ P Q
```

</details>

<details>
<summary><code>same_companion_piece_connected</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:60](../TurmiteLean/Phase3/CompanionHypergraph.lean#L60). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.same_companion_piece_connected : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (K : TurmiteLean.Phase3.Companion T F h γ) (x y : TurmiteLean.Phase3.CompanionSite T F h γ K),
  TurmiteLean.Phase3.PieceConnected T F h γ (TurmiteLean.Phase3.sitePiece T F h γ x.val)
    (TurmiteLean.Phase3.sitePiece T F h γ y.val)
```

</details>

<details>
<summary><code>piece_components_finite</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:64](../TurmiteLean/Phase3/CompanionHypergraph.lean#L64). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_components_finite : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.FinitePorts (TurmiteLean.Phase3.PieceComponent T F h γ)
```

</details>

<details>
<summary><code>piece_connected_no_companion</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:68](../TurmiteLean/Phase3/CompanionHypergraph.lean#L68). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_connected_no_companion : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  (∀ (K : TurmiteLean.Phase3.Companion T F h γ), False) →
    ∀ (P Q : TurmiteLean.Phase3.GammaPiece T F h γ), TurmiteLean.Phase3.PieceConnected T F h γ P Q ↔ P = Q
```

</details>

<details>
<summary><code>piece_singleton_cardinality</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:87](../TurmiteLean/Phase3/CompanionHypergraph.lean#L87). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_singleton_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  (∀ (P Q : TurmiteLean.Phase3.GammaPiece T F h γ), P = Q) →
    TurmiteLean.HasCardinality (TurmiteLean.Phase3.PieceComponent T F h γ) 1
```

</details>

<details>
<summary><code>single_selection_mem</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:101](../TurmiteLean/Phase3/CompanionHypergraph.lean#L101). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_selection_mem : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (x : F.CellIn),
  x ∈ (TurmiteLean.Phase3.singleSelection T F h γ).sites ↔ TurmiteLean.Phase3.SinglePredicate T F h γ x
```

</details>

<details>
<summary><code>attachment_vertex_classify</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:125](../TurmiteLean/Phase3/CompanionHypergraph.lean#L125). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_vertex_classify : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (v : TurmiteLean.Phase3.AttachmentBipartiteVertex T F h γ),
  TurmiteLean.Phase3.selfOrbitClassify T F h γ (TurmiteLean.Phase3.attachmentVertexInSelf T F h γ v) = v
```

</details>

<details>
<summary><code>attachment_dart_vertex</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:148](../TurmiteLean/Phase3/CompanionHypergraph.lean#L148). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_dart_vertex : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (d : TurmiteLean.Phase3.SiteDart (TurmiteLean.Phase3.singleSelection T F h γ)),
  TurmiteLean.Phase3.attachmentVertexInSelf T F h γ
      (TurmiteLean.Phase3.attachmentDartVertex T F h γ ((TurmiteLean.Phase3.attachmentDartBijection T F h γ).toFun d)) =
    TurmiteLean.Phase3.siteVertexOf T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
      (TurmiteLean.Phase3.singleSelection T F h γ) d
```

</details>

<details>
<summary><code>attachment_dart_edge</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:156](../TurmiteLean/Phase3/CompanionHypergraph.lean#L156). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_dart_edge : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (d : TurmiteLean.Phase3.SiteDart (TurmiteLean.Phase3.singleSelection T F h γ)),
  TurmiteLean.Phase3.attachmentDartEdge T F h γ ((TurmiteLean.Phase3.attachmentDartBijection T F h γ).toFun d) =
    TurmiteLean.Phase3.selectedSingle T F h γ d.fst
```

</details>

<details>
<summary><code>single_gamma_base_class</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:159](../TurmiteLean/Phase3/CompanionHypergraph.lean#L159). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_gamma_base_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
      (TurmiteLean.Phase3.gammaIncoming T F h γ x).val =
    TurmiteLean.Phase3.gammaPieceInSelf T F h γ (TurmiteLean.Phase3.sitePiece T F h γ x)
```

</details>

<details>
<summary><code>single_companion_base_class</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:163](../TurmiteLean/Phase3/CompanionHypergraph.lean#L163). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_companion_base_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
      (TurmiteLean.Phase3.incomingOld T F h (TurmiteLean.Phase3.companionVisit T F h γ x)) =
    TurmiteLean.Phase3.companionInSelf T F h γ (TurmiteLean.Phase3.companionOf T F h γ x)
```

</details>

<details>
<summary><code>single_site_base_pair</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:168](../TurmiteLean/Phase3/CompanionHypergraph.lean#L168). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_site_base_pair : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
          (TurmiteLean.Phase3.siteInterval T F h x.val false) =
        TurmiteLean.Phase3.gammaPieceInSelf T F h γ (TurmiteLean.Phase3.sitePiece T F h γ x) ∧
      TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
          (TurmiteLean.Phase3.siteInterval T F h x.val true) =
        TurmiteLean.Phase3.companionInSelf T F h γ (TurmiteLean.Phase3.companionOf T F h γ x) ∨
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
          (TurmiteLean.Phase3.siteInterval T F h x.val true) =
        TurmiteLean.Phase3.gammaPieceInSelf T F h γ (TurmiteLean.Phase3.sitePiece T F h γ x) ∧
      TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
          (TurmiteLean.Phase3.siteInterval T F h x.val false) =
        TurmiteLean.Phase3.companionInSelf T F h γ (TurmiteLean.Phase3.companionOf T F h γ x)
```

</details>

<details>
<summary><code>single_site_base_adjacent</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:187](../TurmiteLean/Phase3/CompanionHypergraph.lean#L187). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_site_base_adjacent : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase3.SiteAdjacent T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
    (TurmiteLean.Phase3.singleSelection T F h γ)
    (TurmiteLean.Phase3.gammaPieceInSelf T F h γ (TurmiteLean.Phase3.sitePiece T F h γ x))
    (TurmiteLean.Phase3.companionInSelf T F h γ (TurmiteLean.Phase3.companionOf T F h γ x))
```

</details>

<details>
<summary><code>attachment_bipartite_adjacent_symm</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:200](../TurmiteLean/Phase3/CompanionHypergraph.lean#L200). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_bipartite_adjacent_symm : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) {v w : TurmiteLean.Phase3.AttachmentBipartiteVertex T F h γ},
  TurmiteLean.Phase3.AttachmentBipartiteAdjacent T F h γ v w →
    TurmiteLean.Phase3.AttachmentBipartiteAdjacent T F h γ w v
```

</details>

<details>
<summary><code>attachment_bipartite_site_iff</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:205](../TurmiteLean/Phase3/CompanionHypergraph.lean#L205). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_bipartite_site_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (v w : TurmiteLean.Phase3.AttachmentBipartiteVertex T F h γ),
  TurmiteLean.Phase3.AttachmentBipartiteAdjacent T F h γ v w ↔
    TurmiteLean.Phase3.SiteAdjacent T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
      (TurmiteLean.Phase3.singleSelection T F h γ) (TurmiteLean.Phase3.attachmentVertexInSelf T F h γ v)
      (TurmiteLean.Phase3.attachmentVertexInSelf T F h γ w)
```

</details>

<details>
<summary><code>companion_component_unique</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:233](../TurmiteLean/Phase3/CompanionHypergraph.lean#L233). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_component_unique : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (K : TurmiteLean.Phase3.Companion T F h γ),
      ∃ C,
        (∃ x, TurmiteLean.Phase3.pieceComponent T F h γ (TurmiteLean.Phase3.sitePiece T F h γ x.val) = C) ∧
          ∀ (D : TurmiteLean.Phase3.PieceComponent T F h γ),
            (∃ x, TurmiteLean.Phase3.pieceComponent T F h γ (TurmiteLean.Phase3.sitePiece T F h γ x.val) = D) → D = C
```

</details>

<details>
<summary><code>companion_component_at_site</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:246](../TurmiteLean/Phase3/CompanionHypergraph.lean#L246). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_component_at_site : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
  TurmiteLean.Phase3.companionPieceComponent T F h γ star K =
    TurmiteLean.Phase3.pieceComponent T F h γ (TurmiteLean.Phase3.sitePiece T F h γ x.val)
```

</details>

<details>
<summary><code>base_piece_component_gamma</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:255](../TurmiteLean/Phase3/CompanionHypergraph.lean#L255). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.base_piece_component_gamma : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (P : TurmiteLean.Phase3.GammaPiece T F h γ),
  TurmiteLean.Phase3.baseToPieceComponent T F h γ star (TurmiteLean.Phase3.gammaPieceInSelf T F h γ P) =
    TurmiteLean.Phase3.pieceComponent T F h γ P
```

</details>

<details>
<summary><code>base_piece_component_companion</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:260](../TurmiteLean/Phase3/CompanionHypergraph.lean#L260). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.base_piece_component_companion : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ),
  TurmiteLean.Phase3.baseToPieceComponent T F h γ star (TurmiteLean.Phase3.companionInSelf T F h γ K) =
    TurmiteLean.Phase3.companionPieceComponent T F h γ star K
```

</details>

<details>
<summary><code>base_site_component_equal</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:265](../TurmiteLean/Phase3/CompanionHypergraph.lean#L265). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.base_site_component_equal : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ)
  (x : TurmiteLean.Phase3.SelectedSite (TurmiteLean.Phase3.singleSelection T F h γ)),
  TurmiteLean.Phase3.baseToPieceComponent T F h γ star
      (TurmiteLean.Phase3.siteVertexOf T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
        (TurmiteLean.Phase3.singleSelection T F h γ) (x, false)) =
    TurmiteLean.Phase3.baseToPieceComponent T F h γ star
      (TurmiteLean.Phase3.siteVertexOf T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
        (TurmiteLean.Phase3.singleSelection T F h γ) (x, true))
```

</details>

<details>
<summary><code>base_piece_component_adjacent</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:277](../TurmiteLean/Phase3/CompanionHypergraph.lean#L277). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.base_piece_component_adjacent : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ)
  {O P : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)},
  TurmiteLean.Phase3.SiteAdjacent T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
      (TurmiteLean.Phase3.singleSelection T F h γ) O P →
    TurmiteLean.Phase3.baseToPieceComponent T F h γ star O = TurmiteLean.Phase3.baseToPieceComponent T F h γ star P
```

</details>

<details>
<summary><code>base_piece_component_connected</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:285](../TurmiteLean/Phase3/CompanionHypergraph.lean#L285). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.base_piece_component_connected : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ)
  {O P : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)},
  TurmiteLean.Phase3.SiteConnected T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
      (TurmiteLean.Phase3.singleSelection T F h γ) O P →
    TurmiteLean.Phase3.baseToPieceComponent T F h γ star O = TurmiteLean.Phase3.baseToPieceComponent T F h γ star P
```

</details>

<details>
<summary><code>piece_adjacent_site_connected</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:292](../TurmiteLean/Phase3/CompanionHypergraph.lean#L292). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_adjacent_site_connected : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (P Q : TurmiteLean.Phase3.GammaPiece T F h γ),
  TurmiteLean.Phase3.PieceAdjacent T F h γ P Q →
    TurmiteLean.Phase3.SiteConnected T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
      (TurmiteLean.Phase3.singleSelection T F h γ) (TurmiteLean.Phase3.gammaPieceInSelf T F h γ P)
      (TurmiteLean.Phase3.gammaPieceInSelf T F h γ Q)
```

</details>

<details>
<summary><code>piece_connected_site_connected</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:303](../TurmiteLean/Phase3/CompanionHypergraph.lean#L303). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_connected_site_connected : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {P Q : TurmiteLean.Phase3.GammaPiece T F h γ},
  TurmiteLean.Phase3.PieceConnected T F h γ P Q →
    TurmiteLean.Phase3.SiteConnected T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
      (TurmiteLean.Phase3.singleSelection T F h γ) (TurmiteLean.Phase3.gammaPieceInSelf T F h γ P)
      (TurmiteLean.Phase3.gammaPieceInSelf T F h γ Q)
```

</details>

<details>
<summary><code>site_connected_piece_iff</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:310](../TurmiteLean/Phase3/CompanionHypergraph.lean#L310). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_connected_piece_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (P Q : TurmiteLean.Phase3.GammaPiece T F h γ),
      TurmiteLean.Phase3.SiteConnected T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
          (TurmiteLean.Phase3.singleSelection T F h γ) (TurmiteLean.Phase3.gammaPieceInSelf T F h γ P)
          (TurmiteLean.Phase3.gammaPieceInSelf T F h γ Q) ↔
        TurmiteLean.Phase3.PieceConnected T F h γ P Q
```

</details>

<details>
<summary><code>piece_component_roundtrip</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:330](../TurmiteLean/Phase3/CompanionHypergraph.lean#L330). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_component_roundtrip : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ),
  TurmiteLean.Phase3.interactionToPieceComponent T F h γ star
      (TurmiteLean.Phase3.pieceToInteractionComponent T F h γ C) =
    C
```

</details>

<details>
<summary><code>every_interaction_component_has_piece</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:335](../TurmiteLean/Phase3/CompanionHypergraph.lean#L335). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.every_interaction_component_has_piece : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀
      (C :
        TurmiteLean.Phase3.InteractionComponent T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
          (TurmiteLean.Phase3.singleSelection T F h γ)),
      ∃ P,
        TurmiteLean.Phase3.interactionComponent T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
            (TurmiteLean.Phase3.singleSelection T F h γ) (TurmiteLean.Phase3.gammaPieceInSelf T F h γ P) =
          C
```

</details>

<details>
<summary><code>interaction_component_roundtrip</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:357](../TurmiteLean/Phase3/CompanionHypergraph.lean#L357). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_component_roundtrip : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ)
  (C :
    TurmiteLean.Phase3.InteractionComponent T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
      (TurmiteLean.Phase3.singleSelection T F h γ)),
  TurmiteLean.Phase3.pieceToInteractionComponent T F h γ
      (TurmiteLean.Phase3.interactionToPieceComponent T F h γ star C) =
    C
```

</details>

<details>
<summary><code>piece_site_component_at_piece</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:373](../TurmiteLean/Phase3/CompanionHypergraph.lean#L373). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_site_component_at_piece : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (P : TurmiteLean.Phase3.GammaPiece T F h γ),
  (TurmiteLean.Phase3.pieceSiteComponentBijection T F h γ star).toFun
      (TurmiteLean.Phase3.interactionComponent T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
        (TurmiteLean.Phase3.singleSelection T F h γ) (TurmiteLean.Phase3.gammaPieceInSelf T F h γ P)) =
    TurmiteLean.Phase3.pieceComponent T F h γ P
```

</details>

<details>
<summary><code>piece_site_component_at_companion</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:378](../TurmiteLean/Phase3/CompanionHypergraph.lean#L378). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_site_component_at_companion : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (K : TurmiteLean.Phase3.Companion T F h γ) (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
  (TurmiteLean.Phase3.pieceSiteComponentBijection T F h γ star).toFun
      (TurmiteLean.Phase3.interactionComponent T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
        (TurmiteLean.Phase3.singleSelection T F h γ) (TurmiteLean.Phase3.companionInSelf T F h γ K)) =
    TurmiteLean.Phase3.pieceComponent T F h γ (TurmiteLean.Phase3.sitePiece T F h γ x.val)
```

</details>

<details>
<summary><code>attachment_toggle_value</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:385](../TurmiteLean/Phase3/CompanionHypergraph.lean#L385). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_toggle_value : ∀ (V : TurmiteLean.Configuration) (x c : TurmiteLean.Cell),
  TurmiteLean.SequentialRepairing.toggle V x c = if c = x then (V c).switch else V c
```

</details>

<details>
<summary><code>attachment_toggles_value</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:390](../TurmiteLean/Phase3/CompanionHypergraph.lean#L390). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_toggles_value : ∀ (F : TurmiteLean.ExchangedCells) (V : TurmiteLean.Configuration)
  (xs : List F.CellIn),
  xs.Nodup →
    ∀ (c : TurmiteLean.Cell),
      TurmiteLean.Phase3.toggleSites V xs c = if ∃ x, x ∈ xs ∧ x.val = c then (V c).switch else V c
```

</details>

<details>
<summary><code>self_then_single_configuration</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:420](../TurmiteLean/Phase3/CompanionHypergraph.lean#L420). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_then_single_configuration : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    TurmiteLean.Phase3.selectedConfiguration (TurmiteLean.Phase3.selfConfiguration T F h γ)
        (TurmiteLean.Phase3.singleSelection T F h γ) =
      F.switchConfiguration T
```

</details>

<details>
<summary><code>piece_block_successor</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:461](../TurmiteLean/Phase3/CompanionHypergraph.lean#L461). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_block_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.pieceBlock T F h γ star (TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J) =
    TurmiteLean.Phase3.pieceBlock T F h γ star J
```

</details>

<details>
<summary><code>piece_block_predecessor</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:467](../TurmiteLean/Phase3/CompanionHypergraph.lean#L467). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_block_predecessor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.pieceBlock T F h γ star (TurmiteLean.Phase2.currentPredecessor T F h (F.switchConfiguration T) J) =
    TurmiteLean.Phase3.pieceBlock T F h γ star J
```

</details>

<details>
<summary><code>piece_block_power</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:473](../TurmiteLean/Phase3/CompanionHypergraph.lean#L473). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_block_power : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (n : Nat) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.pieceBlock T F h γ star
      (TurmiteLean.Phase2.currentIntervalPower T F h (F.switchConfiguration T) n J) =
    TurmiteLean.Phase3.pieceBlock T F h γ star J
```

</details>

<details>
<summary><code>piece_block_native</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:479](../TurmiteLean/Phase3/CompanionHypergraph.lean#L479). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_block_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) {J K : TurmiteLean.Phase2.Interval T F h},
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h (F.switchConfiguration T) J K →
    TurmiteLean.Phase3.pieceBlock T F h γ star J = TurmiteLean.Phase3.pieceBlock T F h γ star K
```

</details>

<details>
<summary><code>piece_block_representative</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:486](../TurmiteLean/Phase3/CompanionHypergraph.lean#L486). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_block_representative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ),
  ∃ J, TurmiteLean.Phase3.pieceBlock T F h γ star J = C
```

</details>

<details>
<summary><code>final_to_piece_class</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:496](../TurmiteLean/Phase3/CompanionHypergraph.lean#L496). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_to_piece_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.finalToPieceComponent T F h γ star
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J) =
    TurmiteLean.Phase3.pieceBlock T F h γ star J
```

</details>

<details>
<summary><code>final_to_piece_surjective</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:500](../TurmiteLean/Phase3/CompanionHypergraph.lean#L500). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_to_piece_surjective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ),
  ∃ O, TurmiteLean.Phase3.finalToPieceComponent T F h γ star O = C
```

</details>

<details>
<summary><code>piece_fibre_iff</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:508](../TurmiteLean/Phase3/CompanionHypergraph.lean#L508). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_fibre_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.pieceBlock T F h γ star J = C ↔
    TurmiteLean.Phase3.blockOf T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
        (TurmiteLean.Phase3.singleSelection T F h γ) J =
      (TurmiteLean.Phase3.pieceSiteComponentBijection T F h γ star).invFun C
```

</details>

<details>
<summary><code>piece_restriction_left_inv</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:538](../TurmiteLean/Phase3/CompanionHypergraph.lean#L538). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_restriction_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ)
  (J : TurmiteLean.Phase3.PieceFibre T F h γ star C),
  (TurmiteLean.Phase3.pieceRestriction T F h γ star C).invFun
      ((TurmiteLean.Phase3.pieceRestriction T F h γ star C).toFun J) =
    J
```

</details>

<details>
<summary><code>piece_restriction_right_inv</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:542](../TurmiteLean/Phase3/CompanionHypergraph.lean#L542). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_restriction_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ)
  (J : TurmiteLean.Phase3.PieceFibre T F h γ star C),
  (TurmiteLean.Phase3.pieceRestriction T F h γ star C).toFun
      ((TurmiteLean.Phase3.pieceRestriction T F h γ star C).invFun J) =
    J
```

</details>

<details>
<summary><code>piece_restricted_power_val</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:550](../TurmiteLean/Phase3/CompanionHypergraph.lean#L550). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_restricted_power_val : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ) (n : Nat)
  (J : TurmiteLean.Phase3.PieceFibre T F h γ star C),
  (TurmiteLean.Phase3.pieceRestrictedPower T F h γ star C n J).val =
    TurmiteLean.Phase2.currentIntervalPower T F h (F.switchConfiguration T) n J.val
```

</details>

<details>
<summary><code>piece_restricted_orbit_iff_native</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:562](../TurmiteLean/Phase3/CompanionHypergraph.lean#L562). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_restricted_orbit_iff_native : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (C : TurmiteLean.Phase3.PieceComponent T F h γ) (J K : TurmiteLean.Phase3.PieceFibre T F h γ star C),
  TurmiteLean.Phase3.PieceRestrictedOrbit T F h γ star C J K ↔
    TurmiteLean.Phase2.CurrentIntervalOrbit T F h (F.switchConfiguration T) J.val K.val
```

</details>

<details>
<summary><code>piece_orbit_rep_at</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:591](../TurmiteLean/Phase3/CompanionHypergraph.lean#L591). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_orbit_rep_at : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ)
  (J : TurmiteLean.Phase2.Interval T F h) (member : TurmiteLean.Phase3.pieceBlock T F h γ star J = C),
  ⟨C, TurmiteLean.Phase3.pieceRestrictedClass T F h γ star C ⟨J, member⟩⟩ =
    TurmiteLean.Phase3.pieceOrbitRepresentative T F h γ star J
```

</details>

<details>
<summary><code>piece_orbit_rep_well_defined</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:596](../TurmiteLean/Phase3/CompanionHypergraph.lean#L596). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_orbit_rep_well_defined : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) {J K : TurmiteLean.Phase2.Interval T F h},
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h (F.switchConfiguration T) J K →
    TurmiteLean.Phase3.pieceOrbitRepresentative T F h γ star J =
      TurmiteLean.Phase3.pieceOrbitRepresentative T F h γ star K
```

</details>

<details>
<summary><code>piece_decomposition_left_inv</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:613](../TurmiteLean/Phase3/CompanionHypergraph.lean#L613). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_decomposition_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ)
  (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T)),
  TurmiteLean.Phase3.pieceOrbitReassemble T F h γ star (TurmiteLean.Phase3.pieceOrbitDecompose T F h γ star O) = O
```

</details>

<details>
<summary><code>piece_decomposition_right_inv</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:617](../TurmiteLean/Phase3/CompanionHypergraph.lean#L617). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_decomposition_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (S : TurmiteLean.Phase3.PieceOrbitSum T F h γ star),
  TurmiteLean.Phase3.pieceOrbitDecompose T F h γ star (TurmiteLean.Phase3.pieceOrbitReassemble T F h γ star S) = S
```

</details>

<details>
<summary><code>piece_decomposition_representative</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:629](../TurmiteLean/Phase3/CompanionHypergraph.lean#L629). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_decomposition_representative : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (J : TurmiteLean.Phase2.Interval T F h),
  (TurmiteLean.Phase3.pieceOrbitDecomposition T F h γ star).toFun
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J) =
    TurmiteLean.Phase3.pieceOrbitRepresentative T F h γ star J
```

</details>

<details>
<summary><code>affected_curve_piece_representative</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:637](../TurmiteLean/Phase3/CompanionHypergraph.lean#L637). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.affected_curve_piece_representative : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.affectedCurveToPieceComponent T F h γ star
      ((TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection T F h (F.switchConfiguration T) ⋯).toFun
        (TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J)) =
    TurmiteLean.Phase3.pieceBlock T F h γ star J
```

</details>

<details>
<summary><code>affected_curve_to_piece_surjective</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:645](../TurmiteLean/Phase3/CompanionHypergraph.lean#L645). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.affected_curve_to_piece_surjective : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (C : TurmiteLean.Phase3.PieceComponent T F h γ),
  ∃ A, TurmiteLean.Phase3.affectedCurveToPieceComponent T F h γ star A = C
```

</details>

<details>
<summary><code>piece_restriction_transfer</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:657](../TurmiteLean/Phase3/CompanionHypergraph.lean#L657). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_restriction_transfer : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ)
  (J : TurmiteLean.Phase3.PieceFibre T F h γ star C),
  (TurmiteLean.Phase3.pieceInteractionFibreBijection T F h γ star C).toFun
      ((TurmiteLean.Phase3.pieceRestriction T F h γ star C).toFun J) =
    (TurmiteLean.Phase3.interactionRestriction T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
          (TurmiteLean.Phase3.singleSelection T F h γ)
          ((TurmiteLean.Phase3.pieceSiteComponentBijection T F h γ star).invFun C)).toFun
      ((TurmiteLean.Phase3.pieceInteractionFibreBijection T F h γ star C).toFun J)
```

</details>

<details>
<summary><code>piece_restriction_inverse_transfer</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:667](../TurmiteLean/Phase3/CompanionHypergraph.lean#L667). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_restriction_inverse_transfer : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (C : TurmiteLean.Phase3.PieceComponent T F h γ) (J : TurmiteLean.Phase3.PieceFibre T F h γ star C),
  (TurmiteLean.Phase3.pieceInteractionFibreBijection T F h γ star C).toFun
      ((TurmiteLean.Phase3.pieceRestriction T F h γ star C).invFun J) =
    (TurmiteLean.Phase3.interactionRestriction T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
          (TurmiteLean.Phase3.singleSelection T F h γ)
          ((TurmiteLean.Phase3.pieceSiteComponentBijection T F h γ star).invFun C)).invFun
      ((TurmiteLean.Phase3.pieceInteractionFibreBijection T F h γ star C).toFun J)
```

</details>

<details>
<summary><code>isolated_piece_no_site_endpoint</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:678](../TurmiteLean/Phase3/CompanionHypergraph.lean#L678). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.isolated_piece_no_site_endpoint : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (P : TurmiteLean.Phase3.GammaPiece T F h γ),
  (∀ (x : TurmiteLean.Phase3.SingleSite T F h γ), TurmiteLean.Phase3.sitePiece T F h γ x ≠ P) →
    ∀ (x : TurmiteLean.Phase3.SelectedSite (TurmiteLean.Phase3.singleSelection T F h γ)) (b : Bool),
      TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
          (TurmiteLean.Phase3.siteInterval T F h x.val b) ≠
        TurmiteLean.Phase3.gammaPieceInSelf T F h γ P
```

</details>

<details>
<summary><code>attachment_isolated_connected</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:698](../TurmiteLean/Phase3/CompanionHypergraph.lean#L698). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_isolated_connected : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U),
  (∀ (x : TurmiteLean.Phase3.SelectedSite A) (b : Bool), TurmiteLean.Phase3.siteVertexOf T F h U A (x, b) ≠ O) →
    ∀ (Q : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U), TurmiteLean.Phase3.SiteConnected T F h U A O Q ↔ Q = O
```

</details>

<details>
<summary><code>attachment_isolated_factor</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:713](../TurmiteLean/Phase3/CompanionHypergraph.lean#L713). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_isolated_factor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U),
  (∀ (x : TurmiteLean.Phase3.SelectedSite A) (b : Bool), TurmiteLean.Phase3.siteVertexOf T F h U A (x, b) ≠ O) →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J = O →
        ∀ (x : TurmiteLean.Phase3.SelectedSite A), TurmiteLean.Phase2.intervalEndSwitch T F h x.val J = J
```

</details>

<details>
<summary><code>attachment_isolated_product</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:726](../TurmiteLean/Phase3/CompanionHypergraph.lean#L726). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_isolated_product : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U),
  (∀ (x : TurmiteLean.Phase3.SelectedSite A) (b : Bool), TurmiteLean.Phase3.siteVertexOf T F h U A (x, b) ≠ O) →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J = O →
        ∀ (xs : List F.CellIn),
          (∀ (x : F.CellIn), x ∈ xs → x ∈ A.sites) →
            TurmiteLean.Phase2.endSwitchProduct T F h (List.map Subtype.val xs) J = J
```

</details>

<details>
<summary><code>attachment_isolated_successor</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:739](../TurmiteLean/Phase3/CompanionHypergraph.lean#L739). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_isolated_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U),
  (∀ (x : TurmiteLean.Phase3.SelectedSite A) (b : Bool), TurmiteLean.Phase3.siteVertexOf T F h U A (x, b) ≠ O) →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J = O →
        TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selectedConfiguration U A) J =
          TurmiteLean.Phase2.currentSuccessor T F h U J
```

</details>

<details>
<summary><code>attachment_isolated_power</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:747](../TurmiteLean/Phase3/CompanionHypergraph.lean#L747). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_isolated_power : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U),
  (∀ (x : TurmiteLean.Phase3.SelectedSite A) (b : Bool), TurmiteLean.Phase3.siteVertexOf T F h U A (x, b) ≠ O) →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J = O →
        ∀ (n : Nat),
          TurmiteLean.Phase2.currentIntervalPower T F h (TurmiteLean.Phase3.selectedConfiguration U A) n J =
            TurmiteLean.Phase2.currentIntervalPower T F h U n J
```

</details>

<details>
<summary><code>attachment_isolated_native</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:759](../TurmiteLean/Phase3/CompanionHypergraph.lean#L759). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_isolated_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U),
  (∀ (x : TurmiteLean.Phase3.SelectedSite A) (b : Bool), TurmiteLean.Phase3.siteVertexOf T F h U A (x, b) ≠ O) →
    ∀ (J K : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J = O →
        (TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selectedConfiguration U A) J K ↔
          TurmiteLean.Phase2.currentIntervalOrbitClass T F h U K = O)
```

</details>

<details>
<summary><code>isolated_piece_successor</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:775](../TurmiteLean/Phase3/CompanionHypergraph.lean#L775). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.isolated_piece_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (P : TurmiteLean.Phase3.GammaPiece T F h γ),
      (∀ (x : TurmiteLean.Phase3.SingleSite T F h γ), TurmiteLean.Phase3.sitePiece T F h γ x ≠ P) →
        ∀ (J : TurmiteLean.Phase2.Interval T F h),
          TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J =
              TurmiteLean.Phase3.gammaPieceInSelf T F h γ P →
            TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J =
              TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J
```

</details>

<details>
<summary><code>isolated_piece_final_native</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:784](../TurmiteLean/Phase3/CompanionHypergraph.lean#L784). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.isolated_piece_final_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (P : TurmiteLean.Phase3.GammaPiece T F h γ),
      (∀ (x : TurmiteLean.Phase3.SingleSite T F h γ), TurmiteLean.Phase3.sitePiece T F h γ x ≠ P) →
        ∀ (J K : TurmiteLean.Phase2.Interval T F h),
          TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J =
              TurmiteLean.Phase3.gammaPieceInSelf T F h γ P →
            (TurmiteLean.Phase2.CurrentIntervalOrbit T F h (F.switchConfiguration T) J K ↔
              TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) K =
                TurmiteLean.Phase3.gammaPieceInSelf T F h γ P)
```

</details>

<details>
<summary><code>isolated_piece_one_final_orbit</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:793](../TurmiteLean/Phase3/CompanionHypergraph.lean#L793). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.isolated_piece_one_final_orbit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (P : TurmiteLean.Phase3.GammaPiece T F h γ),
      (∀ (x : TurmiteLean.Phase3.SingleSite T F h γ), TurmiteLean.Phase3.sitePiece T F h γ x ≠ P) →
        ∃ O,
          ∀ (J : TurmiteLean.Phase2.Interval T F h),
            TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J = O ↔
              TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J =
                TurmiteLean.Phase3.gammaPieceInSelf T F h γ P
```

</details>

<details>
<summary><code>isolated_piece_one_affected_curve</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:812](../TurmiteLean/Phase3/CompanionHypergraph.lean#L812). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.isolated_piece_one_affected_curve : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (P : TurmiteLean.Phase3.GammaPiece T F h γ),
      (∀ (x : TurmiteLean.Phase3.SingleSite T F h γ), TurmiteLean.Phase3.sitePiece T F h γ x ≠ P) →
        ∃ C,
          ∀ (J : TurmiteLean.Phase2.Interval T F h),
            (F.switchConfiguration T).curveComponent (F.global (TurmiteLean.Phase2.intervalEnd T F h J).val) = C.val ↔
              TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J =
                TurmiteLean.Phase3.gammaPieceInSelf T F h γ P
```

</details>

<details>
<summary><code>piece_block_isolated_iff</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:827](../TurmiteLean/Phase3/CompanionHypergraph.lean#L827). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_block_isolated_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (P : TurmiteLean.Phase3.GammaPiece T F h γ),
  (∀ (x : TurmiteLean.Phase3.SingleSite T F h γ), TurmiteLean.Phase3.sitePiece T F h γ x ≠ P) →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.pieceBlock T F h γ star J = TurmiteLean.Phase3.pieceComponent T F h γ P ↔
        TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J =
          TurmiteLean.Phase3.gammaPieceInSelf T F h γ P
```

</details>

<details>
<summary><code>isolated_piece_unique_final_fibre</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:847](../TurmiteLean/Phase3/CompanionHypergraph.lean#L847). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.isolated_piece_unique_final_fibre : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (P : TurmiteLean.Phase3.GammaPiece T F h γ),
  (∀ (x : TurmiteLean.Phase3.SingleSite T F h γ), TurmiteLean.Phase3.sitePiece T F h γ x ≠ P) →
    ∃ O,
      TurmiteLean.Phase3.finalToPieceComponent T F h γ star O = TurmiteLean.Phase3.pieceComponent T F h γ P ∧
        ∀ (Q : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T)),
          TurmiteLean.Phase3.finalToPieceComponent T F h γ star Q = TurmiteLean.Phase3.pieceComponent T F h γ P ↔ Q = O
```

</details>

<details>
<summary><code>isolated_piece_unique_affected_fibre</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:859](../TurmiteLean/Phase3/CompanionHypergraph.lean#L859). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.isolated_piece_unique_affected_fibre : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (P : TurmiteLean.Phase3.GammaPiece T F h γ),
  (∀ (x : TurmiteLean.Phase3.SingleSite T F h γ), TurmiteLean.Phase3.sitePiece T F h γ x ≠ P) →
    ∃ C,
      TurmiteLean.Phase3.affectedCurveToPieceComponent T F h γ star C = TurmiteLean.Phase3.pieceComponent T F h γ P ∧
        ∀ (A : F.AffectedComponents (F.switchConfiguration T)),
          TurmiteLean.Phase3.affectedCurveToPieceComponent T F h γ star A =
              TurmiteLean.Phase3.pieceComponent T F h γ P ↔
            A = C
```

</details>

<details>
<summary><code>attachment_orbit_transport_class</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:883](../TurmiteLean/Phase3/CompanionHypergraph.lean#L883). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.attachment_orbit_transport_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U V : TurmiteLean.Configuration) (equal : U = V)
  (J : TurmiteLean.Phase2.Interval T F h),
  (TurmiteLean.Phase3.attachmentOrbitTransport T F h U V equal).toFun
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h V J
```

</details>

<details>
<summary><code>interaction_piece_sum_left_inv</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:905](../TurmiteLean/Phase3/CompanionHypergraph.lean#L905). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_piece_sum_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ)
  (S :
    TurmiteLean.Phase3.InteractionOrbitSum T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
      (TurmiteLean.Phase3.singleSelection T F h γ)),
  TurmiteLean.Phase3.interactionPieceOrbitSumBackward T F h γ star
      (TurmiteLean.Phase3.interactionPieceOrbitSumForward T F h γ star S) =
    S
```

</details>

<details>
<summary><code>interaction_piece_sum_right_inv</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:911](../TurmiteLean/Phase3/CompanionHypergraph.lean#L911). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_piece_sum_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (S : TurmiteLean.Phase3.PieceOrbitSum T F h γ star),
  TurmiteLean.Phase3.interactionPieceOrbitSumForward T F h γ star
      (TurmiteLean.Phase3.interactionPieceOrbitSumBackward T F h γ star S) =
    S
```

</details>

<details>
<summary><code>piece_decomposition_transfer</code></summary>

Source: [TurmiteLean/Phase3/CompanionHypergraph.lean:925](../TurmiteLean/Phase3/CompanionHypergraph.lean#L925). D5b.4b G4–G5. Supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; independent incidence; STAR for the comparison/transfer. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.piece_decomposition_transfer : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ)
  (O :
    TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h
      (TurmiteLean.Phase3.selectedConfiguration (TurmiteLean.Phase3.selfConfiguration T F h γ)
        (TurmiteLean.Phase3.singleSelection T F h γ))),
  (TurmiteLean.Phase3.pieceOrbitDecomposition T F h γ star).toFun
      ((TurmiteLean.Phase3.attachmentOrbitTransport T F h
            (TurmiteLean.Phase3.selectedConfiguration (TurmiteLean.Phase3.selfConfiguration T F h γ)
              (TurmiteLean.Phase3.singleSelection T F h γ))
            (F.switchConfiguration T) ⋯).toFun
        O) =
    (TurmiteLean.Phase3.interactionPieceOrbitSumBijection T F h γ star).toFun
      ((TurmiteLean.Phase3.interactionOrbitDecomposition T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
            (TurmiteLean.Phase3.singleSelection T F h γ)).toFun
        O)
```

</details>

<details>
<summary><code>single_site_of_visit_cell</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:24](../TurmiteLean/Phase3/CompanionIncidence.lean#L24). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_site_of_visit_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (v : TurmiteLean.Phase3.OldVisit F)
  (nonGamma : TurmiteLean.Phase3.ownerOldVisit T F h v ≠ γ),
  (TurmiteLean.Phase3.singleSiteOfNonGammaVisit T F h γ star v nonGamma).val = v.val.cell
```

</details>

<details>
<summary><code>single_site_of_visit_companion</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:28](../TurmiteLean/Phase3/CompanionIncidence.lean#L28). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_site_of_visit_companion : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (v : TurmiteLean.Phase3.OldVisit F)
  (nonGamma : TurmiteLean.Phase3.ownerOldVisit T F h v ≠ γ),
  TurmiteLean.Phase3.companionVisit T F h γ (TurmiteLean.Phase3.singleSiteOfNonGammaVisit T F h γ star v nonGamma) = v
```

</details>

<details>
<summary><code>star_other_visit_gamma</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:33](../TurmiteLean/Phase3/CompanionIncidence.lean#L33). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.star_other_visit_gamma : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (v : TurmiteLean.Phase3.OldVisit F),
      TurmiteLean.Phase3.ownerOldVisit T F h v ≠ γ →
        TurmiteLean.Phase3.ownerOldVisit T F h (TurmiteLean.Phase2.oppositeEntry F v) = γ
```

</details>

<details>
<summary><code>companion_visit_site_left_inv</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:50](../TurmiteLean/Phase3/CompanionIncidence.lean#L50). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_visit_site_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (v : TurmiteLean.Phase3.CompanionVisit T F h γ K),
  TurmiteLean.Phase3.visitFromCompanionSite T F h γ K (TurmiteLean.Phase3.siteFromCompanionVisit T F h γ star K v) = v
```

</details>

<details>
<summary><code>companion_visit_site_right_inv</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:57](../TurmiteLean/Phase3/CompanionIncidence.lean#L57). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_visit_site_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
  TurmiteLean.Phase3.siteFromCompanionVisit T F h γ star K (TurmiteLean.Phase3.visitFromCompanionSite T F h γ K x) = x
```

</details>

<details>
<summary><code>companion_site_nonempty</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:72](../TurmiteLean/Phase3/CompanionIncidence.lean#L72). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_site_nonempty : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ → ∀ (K : TurmiteLean.Phase3.Companion T F h γ), ∃ _x, True
```

</details>

<details>
<summary><code>gamma_visit_first</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:85](../TurmiteLean/Phase3/CompanionIncidence.lean#L85). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_visit_first : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase3.siteInterval T F h x.val false) = γ →
    TurmiteLean.Phase3.gammaVisit T F h γ x = TurmiteLean.Phase2.cellFirstEntry F x.val
```

</details>

<details>
<summary><code>gamma_visit_second</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:90](../TurmiteLean/Phase3/CompanionIncidence.lean#L90). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_visit_second : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase3.siteInterval T F h x.val false) ≠ γ →
    TurmiteLean.Phase3.gammaVisit T F h γ x = TurmiteLean.Phase2.cellSecondEntry F x.val
```

</details>

<details>
<summary><code>single_incoming_pair</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:95](../TurmiteLean/Phase3/CompanionIncidence.lean#L95). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_incoming_pair : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  (TurmiteLean.Phase3.gammaIncoming T F h γ x).val = TurmiteLean.Phase3.siteInterval T F h x.val false ∧
      TurmiteLean.Phase3.incomingOld T F h (TurmiteLean.Phase3.companionVisit T F h γ x) =
        TurmiteLean.Phase3.siteInterval T F h x.val true ∨
    (TurmiteLean.Phase3.gammaIncoming T F h γ x).val = TurmiteLean.Phase3.siteInterval T F h x.val true ∧
      TurmiteLean.Phase3.incomingOld T F h (TurmiteLean.Phase3.companionVisit T F h γ x) =
        TurmiteLean.Phase3.siteInterval T F h x.val false
```

</details>

<details>
<summary><code>self_factor_off_non_self</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:111](../TurmiteLean/Phase3/CompanionIncidence.lean#L111). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_factor_off_non_self : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (x : F.CellIn),
  TurmiteLean.Phase3.SelfPredicate T F h γ x →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      ¬TurmiteLean.Phase3.SelfPredicate T F h γ (TurmiteLean.Phase2.intervalEnd T F h J).val.cell →
        TurmiteLean.Phase2.intervalEndSwitch T F h x J = J
```

</details>

<details>
<summary><code>self_product_off_non_self</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:118](../TurmiteLean/Phase3/CompanionIncidence.lean#L118). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_product_off_non_self : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (xs : List F.CellIn),
  (∀ (x : F.CellIn), x ∈ xs → TurmiteLean.Phase3.SelfPredicate T F h γ x) →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      ¬TurmiteLean.Phase3.SelfPredicate T F h γ (TurmiteLean.Phase2.intervalEnd T F h J).val.cell →
        TurmiteLean.Phase2.endSwitchProduct T F h (List.map Subtype.val xs) J = J
```

</details>

<details>
<summary><code>self_non_self_successor</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:128](../TurmiteLean/Phase3/CompanionIncidence.lean#L128). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_non_self_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase2.Interval T F h),
  ¬TurmiteLean.Phase3.SelfPredicate T F h γ (TurmiteLean.Phase2.intervalEnd T F h J).val.cell →
    TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J =
      TurmiteLean.Phase2.currentSuccessor T F h T J
```

</details>

<details>
<summary><code>single_site_successor</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:135](../TurmiteLean/Phase3/CompanionIncidence.lean#L135). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_site_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  (TurmiteLean.Phase3.gammaRestriction T F h γ).toFun (TurmiteLean.Phase3.gammaIncoming T F h γ x) =
    TurmiteLean.Phase3.gammaOutgoing T F h γ x
```

</details>

<details>
<summary><code>single_site_flanks_same_piece</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:147](../TurmiteLean/Phase3/CompanionIncidence.lean#L147). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_site_flanks_same_piece : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase3.pieceOf T F h γ (TurmiteLean.Phase3.gammaIncoming T F h γ x) =
    TurmiteLean.Phase3.pieceOf T F h γ (TurmiteLean.Phase3.gammaOutgoing T F h γ x)
```

</details>

<details>
<summary><code>site_piece_outgoing</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:153](../TurmiteLean/Phase3/CompanionIncidence.lean#L153). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_piece_outgoing : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase3.sitePiece T F h γ x =
    TurmiteLean.Phase3.pieceOf T F h γ (TurmiteLean.Phase3.gammaOutgoing T F h γ x)
```

</details>

<details>
<summary><code>companion_visit_rotation_left_inv</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:164](../TurmiteLean/Phase3/CompanionIncidence.lean#L164). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_visit_rotation_left_inv : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (K : TurmiteLean.Phase3.Companion T F h γ)
  (v : TurmiteLean.Phase3.CompanionVisit T F h γ K),
  TurmiteLean.Phase3.companionVisitPrev T F h γ K (TurmiteLean.Phase3.companionVisitNext T F h γ K v) = v
```

</details>

<details>
<summary><code>companion_visit_rotation_right_inv</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:170](../TurmiteLean/Phase3/CompanionIncidence.lean#L170). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_visit_rotation_right_inv : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (K : TurmiteLean.Phase3.Companion T F h γ)
  (v : TurmiteLean.Phase3.CompanionVisit T F h γ K),
  TurmiteLean.Phase3.companionVisitNext T F h γ K (TurmiteLean.Phase3.companionVisitPrev T F h γ K v) = v
```

</details>

<details>
<summary><code>companion_visit_rotation_incoming</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:183](../TurmiteLean/Phase3/CompanionIncidence.lean#L183). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_visit_rotation_incoming : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (K : TurmiteLean.Phase3.Companion T F h γ)
  (v : TurmiteLean.Phase3.CompanionVisit T F h γ K),
  TurmiteLean.Phase3.incomingOld T F h (TurmiteLean.Phase3.companionVisitNext T F h γ K v).val =
    TurmiteLean.Phase2.currentSuccessor T F h T (TurmiteLean.Phase3.incomingOld T F h v.val)
```

</details>

<details>
<summary><code>companion_visit_power_incoming</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:193](../TurmiteLean/Phase3/CompanionIncidence.lean#L193). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_visit_power_incoming : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (K : TurmiteLean.Phase3.Companion T F h γ) (n : Nat) (v : TurmiteLean.Phase3.CompanionVisit T F h γ K),
  TurmiteLean.Phase3.incomingOld T F h (TurmiteLean.Phase3.companionVisitPower T F h γ K n v).val =
    TurmiteLean.Phase2.currentIntervalPower T F h T n (TurmiteLean.Phase3.incomingOld T F h v.val)
```

</details>

<details>
<summary><code>companion_visit_one_orbit</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:205](../TurmiteLean/Phase3/CompanionIncidence.lean#L205). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_visit_one_orbit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (K : TurmiteLean.Phase3.Companion T F h γ) (v w : TurmiteLean.Phase3.CompanionVisit T F h γ K),
  TurmiteLean.Phase3.CompanionVisitOrbit T F h γ K v w
```

</details>

<details>
<summary><code>companion_site_rotation_visit</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:225](../TurmiteLean/Phase3/CompanionIncidence.lean#L225). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_site_rotation_visit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
  TurmiteLean.Phase3.companionVisit T F h γ ((TurmiteLean.Phase3.companionSiteRotation T F h γ star K).toFun x).val =
    TurmiteLean.Phase3.oldEndVisit T F h
      (TurmiteLean.Phase3.outgoingOld T F h (TurmiteLean.Phase3.companionVisit T F h γ x.val))
```

</details>

<details>
<summary><code>companion_attachment_routing</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:234](../TurmiteLean/Phase3/CompanionIncidence.lean#L234). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_attachment_routing : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T)
        (TurmiteLean.Phase3.gammaIncoming T F h γ x.val).val =
      TurmiteLean.Phase3.outgoingOld T F h (TurmiteLean.Phase3.companionVisit T F h γ x.val) ∧
    TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T)
        (TurmiteLean.Phase3.outgoingOld T F h (TurmiteLean.Phase3.companionVisit T F h γ x.val)) =
      (TurmiteLean.Phase3.gammaOutgoing T F h γ
          ((TurmiteLean.Phase3.companionSiteRotation T F h γ star K).toFun x).val).val
```

</details>

<details>
<summary><code>non_gamma_flanks_gamma</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:247](../TurmiteLean/Phase3/CompanionIncidence.lean#L247). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.non_gamma_flanks_gamma : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOldVisit T F h
        (TurmiteLean.Phase2.oppositeEntry F (TurmiteLean.Phase3.oldStartVisit T F h J)) =
      γ →
    TurmiteLean.Phase3.ownerOldVisit T F h
          (TurmiteLean.Phase2.oppositeEntry F (TurmiteLean.Phase3.oldEndVisit T F h J)) =
        γ →
      TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase3.leftOldFlank T F h J) = γ ∧
        TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase3.rightOldFlank T F h J) = γ
```

</details>

<details>
<summary><code>star_non_gamma_flanks</code></summary>

Source: [TurmiteLean/Phase3/CompanionIncidence.lean:253](../TurmiteLean/Phase3/CompanionIncidence.lean#L253). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.star_non_gamma_flanks : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.ownerOld T F h J ≠ γ →
        TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase3.leftOldFlank T F h J) = γ ∧
          TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase3.rightOldFlank T F h J) = γ
```

</details>

<details>
<summary><code>flanking_box_exact</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingBounds.lean:20](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L20). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.flanking_box_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase3.FlankingSupport T F h J) (TurmiteLean.Phase3.flankingBox T F h J)
```

</details>

<details>
<summary><code>left_flank_end_cell</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingBounds.lean:25](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L25). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.left_flank_end_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.intervalEndCell T F h (TurmiteLean.Phase3.leftOldFlank T F h J) =
    TurmiteLean.Phase3.intervalStartCell T F h J
```

</details>

<details>
<summary><code>left_flank_native_class</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingBounds.lean:31](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L31). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.left_flank_native_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T)
      (TurmiteLean.Phase3.leftOldFlank T F h J) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J
```

</details>

<details>
<summary><code>right_flank_native_class</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingBounds.lean:36](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L36). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.right_flank_native_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T)
      (TurmiteLean.Phase3.rightOldFlank T F h J) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J
```

</details>

<details>
<summary><code>full_final_flanking_support</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingBounds.lean:41](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L41). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.full_final_flanking_support : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (H : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T))
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J = H →
    ∀ (c : TurmiteLean.Cell),
      TurmiteLean.Phase3.FlankingSupport T F h J c → TurmiteLean.Phase3.FullNativeSupport T F h H c
```

</details>

<details>
<summary><code>full_final_flanking_box</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingBounds.lean:51](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L51). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.full_final_flanking_box : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (H : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T))
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J = H →
    TurmiteLean.BoundingBox.Below (TurmiteLean.Phase3.flankingBox T F h J) (TurmiteLean.Phase3.fullFinalBox T F h H)
```

</details>

<details>
<summary><code>flanking_box_nonempty</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingBounds.lean:57](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L57). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.flanking_box_nonempty : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.flankingBox T F h J ≠ TurmiteLean.BoundingBox.empty
```

</details>

<details>
<summary><code>gamma_return_flanking_support</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingBounds.lean:66](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L66). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_flanking_support : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J =
      TurmiteLean.Phase3.gammaReturnToFinal T F h γ star O →
    ∀ (c : TurmiteLean.Cell),
      TurmiteLean.Phase3.FlankingSupport T F h J c → TurmiteLean.Phase3.GammaReturnSupport T F h γ star O c
```

</details>

<details>
<summary><code>gamma_return_flanking_box</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingBounds.lean:71](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L71). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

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

</details>

<details>
<summary><code>GammaFlankingExamples.two_piece_raw_boxes</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingExamples.lean:13](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L13). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaFlankingExamples.two_piece_raw_boxes : TurmiteLean.Phase2.intervalBox
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 3) =
    TurmiteLean.BoundingBoxExamples.rect (-1) (-1) 0 1 ⋯ ⋯ ∧
  TurmiteLean.Phase2.intervalBox TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 1) =
      TurmiteLean.Phase3.GammaFlankingExamples.twoPieceFlankBox ∧
    TurmiteLean.Phase2.intervalBox TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 5) =
      TurmiteLean.BoundingBox.empty
```

</details>

<details>
<summary><code>GammaFlankingExamples.two_piece_empty_and_sites</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingExamples.lean:29](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L29). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaFlankingExamples.two_piece_empty_and_sites : (∀ (c : TurmiteLean.Cell),
    ¬TurmiteLean.Phase2.IntervalSupport TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 5)
        c) ∧
  TurmiteLean.Phase3.intervalStartCell TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 5) =
      (0, 1) ∧
    TurmiteLean.Phase3.intervalEndCell TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 5) =
      (0, 2)
```

</details>

<details>
<summary><code>GammaFlankingExamples.two_piece_flanking_box</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingExamples.lean:40](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L40). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaFlankingExamples.two_piece_flanking_box : TurmiteLean.Phase3.flankingBox
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
    TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 5) =
  TurmiteLean.Phase3.GammaFlankingExamples.twoPieceFlankBox
```

</details>

<details>
<summary><code>GammaFlankingExamples.two_piece_different_pieces_one_curve</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingExamples.lean:47](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L47). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaFlankingExamples.two_piece_different_pieces_one_curve : TurmiteLean.Phase3.pieceOf
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
      (TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGammaInterval 3 ⋯) ≠
    TurmiteLean.Phase3.pieceOf TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
      (TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGammaInterval 1 ⋯) ∧
  TurmiteLean.Phase3.gammaReturnClass TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star
      (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 3 ⋯) =
    TurmiteLean.Phase3.gammaReturnClass TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star
      (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 1 ⋯)
```

</details>

<details>
<summary><code>GammaFlankingExamples.two_piece_bound</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingExamples.lean:55](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L55). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaFlankingExamples.two_piece_bound : TurmiteLean.BoundingBox.Below
  (TurmiteLean.Phase3.flankingBox TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 5))
  (TurmiteLean.Phase3.gammaReturnBox TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star
    (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star
      (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 3 ⋯)))
```

</details>

<details>
<summary><code>GammaFlankingExamples.two_piece_boxes_control</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingExamples.lean:63](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L63). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaFlankingExamples.two_piece_boxes_control : TurmiteLean.Phase3.flankingBox
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 5) =
    TurmiteLean.Phase3.GammaFlankingExamples.twoPieceFlankBox ∧
  TurmiteLean.Phase3.gammaReturnBox TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star
      (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star
        (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 3 ⋯)) =
    TurmiteLean.Phase3.GammaReturnBoxExamples.twoPieceBox
```

</details>

<details>
<summary><code>GammaFlankingExamples.unary_repeated_flanks</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingExamples.lean:69](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L69). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaFlankingExamples.unary_repeated_flanks : ∀ (i : Fin 2),
  TurmiteLean.Phase3.leftOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
      TurmiteLean.Phase3.rightOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) ∧
    TurmiteLean.Phase3.intervalStartCell TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
      TurmiteLean.Phase3.intervalEndCell TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i)
```

</details>

<details>
<summary><code>GammaFlankingExamples.c1_orbitwise_bound</code></summary>

Source: [TurmiteLean/Phase3/GammaFlankingExamples.lean:83](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L83). D5b.5b S3. Supporting P5 local comparator β-plus; D5b.5a §7; MECHANISM lines 17923–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaFlankingExamples.c1_orbitwise_bound : ∀ (i : Fin 4),
  TurmiteLean.Phase3.GammaReturnExamples.c1GammaFlag i = true →
    TurmiteLean.BoundingBox.Below
      (TurmiteLean.Phase3.flankingBox TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i))
      (TurmiteLean.Phase3.GammaReturnBoxExamples.c1Expected i)
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.physical_support_exact</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:12](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L12). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.physical_support_exact : ∀ (T : TurmiteLean.Configuration)
  (p : TurmiteLean.LatticeHalfEdge) (n : Nat),
  0 < n →
    T.curveGraph.power n p = p ∧ T.curveGraph.power n (TurmiteLean.cross p) = TurmiteLean.cross p →
      ∀ (b : TurmiteLean.BoundingBox.OptionalBox),
        TurmiteLean.BoundingBox.ofCells (TurmiteLean.BoundingBoxExamples.actualCells T p n) = b →
          TurmiteLean.BoundingBox.Exact (T.CurveSupport (T.curveComponent p)) b
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.physical_support_subset</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:21](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L21). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.physical_support_subset : ∀ (T U : TurmiteLean.Configuration)
  (p q : TurmiteLean.LatticeHalfEdge) (m n : Nat),
  0 < m →
    0 < n →
      T.curveGraph.power m p = p ∧ T.curveGraph.power m (TurmiteLean.cross p) = TurmiteLean.cross p →
        U.curveGraph.power n q = q ∧ U.curveGraph.power n (TurmiteLean.cross q) = TurmiteLean.cross q →
          TurmiteLean.BoundingBoxExamples.actualCells T p m ⊆ TurmiteLean.BoundingBoxExamples.actualCells U q n →
            ∀ (c : TurmiteLean.Cell), T.CurveSupport (T.curveComponent p) c → U.CurveSupport (U.curveComponent q) c
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c3_first_returns</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:38](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L38). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c3_first_returns : ∀ (s : TurmiteLean.Side),
  TurmiteLean.SegmentExtraction.FirstReturn TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old
    TurmiteLean.Phase3.GammaGrowthBinExamples.c3F (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Port s)
    (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Port (TurmiteLean.Phase3.GammaGrowthBinExamples.c3EndSide s))
    (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Length s)
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c3_terminates</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:45](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L45). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c3_terminates : TurmiteLean.SegmentExtraction.Terminates
  TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old TurmiteLean.Phase3.GammaGrowthBinExamples.c3F
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c3_periods</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:58](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L58). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c3_periods : (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveGraph.power
        12 (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east) =
      TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east ∧
    TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveGraph.power 12
        (TurmiteLean.cross (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east)) =
      TurmiteLean.cross (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east)) ∧
  (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveGraph.power 4
          (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.west) =
        TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.west ∧
      TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveGraph.power 4
          (TurmiteLean.cross (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.west)) =
        TurmiteLean.cross (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.west)) ∧
    (TurmiteLean.Phase3.GammaGrowthBinExamples.c3F.switchConfiguration
                TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old).curveGraph.power
          16 (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east) =
        TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east ∧
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3F.switchConfiguration
                TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old).curveGraph.power
          16 (TurmiteLean.cross (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east)) =
        TurmiteLean.cross (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east)
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c3_old_boxes</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:66](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L66). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c3_old_boxes : TurmiteLean.BoundingBox.Exact
    (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.CurveSupport
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveComponent
        (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east)))
    TurmiteLean.Phase3.GammaGrowthBinExamples.c3Box ∧
  TurmiteLean.BoundingBox.Exact
    (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.CurveSupport
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveComponent
        (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.west)))
    TurmiteLean.Phase3.GammaGrowthBinExamples.c3GammaBox
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c3_final_box</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:71](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L71). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c3_final_box : TurmiteLean.BoundingBoxReconstruction.curveBox
    TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old TurmiteLean.Phase3.GammaGrowthBinExamples.c3F
    TurmiteLean.Phase3.GammaGrowthBinExamples.c3_terminates
    (TurmiteLean.Reconstruction.newComponent TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old
      TurmiteLean.Phase3.GammaGrowthBinExamples.c3F
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Port TurmiteLean.Side.east)) =
  TurmiteLean.Phase3.GammaGrowthBinExamples.c3Box
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c3_companion_retained</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:75](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L75). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c3_companion_retained : ∀ (c : TurmiteLean.Cell),
  TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.CurveSupport
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveComponent
        (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east))
      c →
    (TurmiteLean.Phase3.GammaGrowthBinExamples.c3F.switchConfiguration
          TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old).CurveSupport
      ((TurmiteLean.Phase3.GammaGrowthBinExamples.c3F.switchConfiguration
            TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old).curveComponent
        (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east))
      c
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c3_added_support</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:79](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L79). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c3_added_support : ∀ (c : TurmiteLean.Cell),
  c = (-2, 0) ∨ c = (-2, 1) ∨ c = (-1, 1) →
    ¬TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.CurveSupport
          (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveComponent
            (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east))
          c ∧
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3F.switchConfiguration
            TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old).CurveSupport
        ((TurmiteLean.Phase3.GammaGrowthBinExamples.c3F.switchConfiguration
              TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old).curveComponent
          (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east))
        c
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c3_physical_attachment</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:86](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L86). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c3_physical_attachment : TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveComponent
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east) ≠
    TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveComponent
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.west) ∧
  (TurmiteLean.Phase3.GammaGrowthBinExamples.c3F.switchConfiguration
          TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old).curveComponent
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east) =
    (TurmiteLean.Phase3.GammaGrowthBinExamples.c3F.switchConfiguration
          TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old).curveComponent
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.west)
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c3_growth_control</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:101](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L101). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c3_growth_control : TurmiteLean.BoundingBox.Exact
    (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.CurveSupport
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveComponent
        (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east)))
    TurmiteLean.Phase3.GammaGrowthBinExamples.c3Box ∧
  TurmiteLean.BoundingBoxReconstruction.curveBox TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old
        TurmiteLean.Phase3.GammaGrowthBinExamples.c3F TurmiteLean.Phase3.GammaGrowthBinExamples.c3_terminates
        (TurmiteLean.Reconstruction.newComponent TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old
          TurmiteLean.Phase3.GammaGrowthBinExamples.c3F
          (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Port TurmiteLean.Side.east)) =
      TurmiteLean.Phase3.GammaGrowthBinExamples.c3Box ∧
    TurmiteLean.Phase3.inclusiveDiameter TurmiteLean.Phase3.GammaGrowthBinExamples.c3Box = 4 ∧
      TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold 2
          TurmiteLean.Phase3.GammaGrowthBinExamples.c3Box ∧
        ¬TurmiteLean.Phase3.StrictBoxGrowth TurmiteLean.Phase3.GammaGrowthBinExamples.c3Box
            TurmiteLean.Phase3.GammaGrowthBinExamples.c3Box
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c3_entry_ports</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:108](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L108). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c3_entry_ports : TurmiteLean.TruchetOrientation.isEntry
      (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east) =
    true ∧
  TurmiteLean.TruchetOrientation.isEntry (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.west) = true
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c3_support_union</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:111](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L111). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c3_support_union : ∀ (c : TurmiteLean.Cell),
  (TurmiteLean.Phase3.GammaGrowthBinExamples.c3F.switchConfiguration
          TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old).CurveSupport
      ((TurmiteLean.Phase3.GammaGrowthBinExamples.c3F.switchConfiguration
            TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old).curveComponent
        (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east))
      c ↔
    TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.CurveSupport
        (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveComponent
          (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.east))
        c ∨
      TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.CurveSupport
        (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Old.curveComponent
          (TurmiteLean.Phase3.GammaGrowthBinExamples.c3Seed TurmiteLean.Side.west))
        c
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.blank_old_box</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:123](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L123). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.blank_old_box : TurmiteLean.BoundingBox.Exact
  (TurmiteLean.GeometricExamples.blank.CurveSupport
    (TurmiteLean.GeometricExamples.blank.curveComponent
      (TurmiteLean.GeometricExamples.single.global (TurmiteLean.GeometricExamples.origin TurmiteLean.Side.north))))
  TurmiteLean.BoundingBoxExamples.northBox
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.blank_whole_retention</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:126](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L126). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.blank_whole_retention : ∀ (c : TurmiteLean.Cell),
  TurmiteLean.GeometricExamples.blank.CurveSupport
      (TurmiteLean.GeometricExamples.blank.curveComponent
        (TurmiteLean.GeometricExamples.single.global (TurmiteLean.GeometricExamples.origin TurmiteLean.Side.north)))
      c →
    (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.blank).CurveSupport
      ((TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.blank).curveComponent
        (TurmiteLean.GeometricExamples.single.global (TurmiteLean.GeometricExamples.origin TurmiteLean.Side.north)))
      c
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.blank_growth_same_bin</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:131](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L131). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.blank_growth_same_bin : TurmiteLean.Phase3.StrictBoxGrowth
    TurmiteLean.BoundingBoxExamples.northBox TurmiteLean.BoundingBoxExamples.joinedBox ∧
  TurmiteLean.Phase3.inclusiveDiameter TurmiteLean.BoundingBoxExamples.northBox = 2 ∧
    TurmiteLean.Phase3.inclusiveDiameter TurmiteLean.BoundingBoxExamples.joinedBox = 3 ∧
      TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold 1 TurmiteLean.BoundingBoxExamples.northBox ∧
        TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold 1 TurmiteLean.BoundingBoxExamples.joinedBox ∧
          ¬TurmiteLean.Phase3.BinPromotion TurmiteLean.Phase3.dyadicThreshold TurmiteLean.BoundingBoxExamples.northBox
              TurmiteLean.BoundingBoxExamples.joinedBox
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c1_old_physical_boxes</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:142](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L142). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c1_old_physical_boxes : TurmiteLean.BoundingBox.Exact
    (TurmiteLean.Phase3.InteractionBlocksExamples.c1Old.CurveSupport
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Old.curveComponent
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.global
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry 0).val)))
    TurmiteLean.BoundingBoxExamples.northBox ∧
  TurmiteLean.BoundingBox.Exact
    (TurmiteLean.Phase3.InteractionBlocksExamples.c1Old.CurveSupport
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Old.curveComponent
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.global
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry 1).val)))
    TurmiteLean.Phase3.GammaGrowthBinExamples.c1OldCompanionBox
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c1_strict_same_diameter</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:148](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L148). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c1_strict_same_diameter : TurmiteLean.Phase3.StrictBoxGrowth
    TurmiteLean.Phase3.GammaGrowthBinExamples.c1OldCompanionBox TurmiteLean.Phase3.GammaReturnBoxExamples.c1LargeBox ∧
  TurmiteLean.Phase3.inclusiveDiameter TurmiteLean.Phase3.GammaGrowthBinExamples.c1OldCompanionBox = 4 ∧
    TurmiteLean.Phase3.inclusiveDiameter TurmiteLean.Phase3.GammaReturnBoxExamples.c1LargeBox = 4
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.c1_not_whole_gamma</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:152](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L152). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.c1_not_whole_gamma : ¬TurmiteLean.BoundingBox.Below
      TurmiteLean.BoundingBoxExamples.northBox TurmiteLean.Phase3.GammaReturnBoxExamples.c1SmallBox ∧
  ¬∀ (c : TurmiteLean.Cell),
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old.CurveSupport
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1Old.curveComponent
            (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.global
              (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry 0).val))
          c →
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.switchConfiguration
              TurmiteLean.Phase3.InteractionBlocksExamples.c1Old).CurveSupport
          ((TurmiteLean.Phase3.InteractionBlocksExamples.c1F.switchConfiguration
                TurmiteLean.Phase3.InteractionBlocksExamples.c1Old).curveComponent
            (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.global
              (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry 0).val))
          c
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.two_piece_growth_same_bin</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:165](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L165). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.two_piece_growth_same_bin : TurmiteLean.Phase3.StrictBoxGrowth
    TurmiteLean.Phase3.GammaFlankingExamples.twoPieceFlankBox TurmiteLean.Phase3.GammaReturnBoxExamples.twoPieceBox ∧
  TurmiteLean.Phase3.inclusiveDiameter TurmiteLean.Phase3.GammaFlankingExamples.twoPieceFlankBox = 4 ∧
    TurmiteLean.Phase3.inclusiveDiameter TurmiteLean.Phase3.GammaReturnBoxExamples.twoPieceBox = 5 ∧
      TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold 2
          TurmiteLean.Phase3.GammaFlankingExamples.twoPieceFlankBox ∧
        TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold 2
            TurmiteLean.Phase3.GammaReturnBoxExamples.twoPieceBox ∧
          ¬TurmiteLean.Phase3.BinPromotion TurmiteLean.Phase3.dyadicThreshold
              TurmiteLean.Phase3.GammaFlankingExamples.twoPieceFlankBox
              TurmiteLean.Phase3.GammaReturnBoxExamples.twoPieceBox
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.separated_point_bins</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:174](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L174). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.separated_point_bins : TurmiteLean.Phase3.InScaleBin
    TurmiteLean.Phase3.dyadicThreshold 0 (TurmiteLean.BoundingBox.point (0, 0)) ∧
  TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold 0 (TurmiteLean.BoundingBox.point (7, 0)) ∧
    TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold 3
      (TurmiteLean.BoundingBox.hull (TurmiteLean.BoundingBox.point (0, 0)) (TurmiteLean.BoundingBox.point (7, 0)))
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.threshold_three_to_four</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:181](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L181). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.threshold_three_to_four : TurmiteLean.Phase3.inclusiveDiameter
      TurmiteLean.BoundingBoxExamples.joinedBox =
    3 ∧
  TurmiteLean.Phase3.inclusiveDiameter TurmiteLean.Phase3.GammaGrowthBinExamples.diameterFourBox = 4 ∧
    TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold 1 TurmiteLean.BoundingBoxExamples.joinedBox ∧
      TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold 2
          TurmiteLean.Phase3.GammaGrowthBinExamples.diameterFourBox ∧
        TurmiteLean.Phase3.BinPromotion TurmiteLean.Phase3.dyadicThreshold TurmiteLean.BoundingBoxExamples.joinedBox
          TurmiteLean.Phase3.GammaGrowthBinExamples.diameterFourBox
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.empty_no_bin</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:188](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L188). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.empty_no_bin : ∀ (k : Nat),
  TurmiteLean.Phase3.inclusiveDiameter none = 0 ∧
    ¬TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold k none
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.hull_not_max_constituent_bin</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:192](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L192). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.hull_not_max_constituent_bin : ¬TurmiteLean.Phase3.InScaleBin
    TurmiteLean.Phase3.dyadicThreshold (max 0 0)
    (TurmiteLean.BoundingBox.hull (TurmiteLean.BoundingBox.point (0, 0)) (TurmiteLean.BoundingBox.point (7, 0)))
```

</details>

<details>
<summary><code>GammaGrowthBinExamples.one_and_multiple_bin_controls</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBinExamples.lean:197](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L197). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaGrowthBinExamples.one_and_multiple_bin_controls : TurmiteLean.Phase3.InScaleBin
    TurmiteLean.Phase3.dyadicThreshold (1 + 1) TurmiteLean.Phase3.GammaGrowthBinExamples.diameterFourBox ∧
  ∃ l,
    TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold l
        (TurmiteLean.BoundingBox.hull (TurmiteLean.BoundingBox.point (0, 0)) (TurmiteLean.BoundingBox.point (7, 0))) ∧
      0 + 2 ≤ l
```

</details>

<details>
<summary><code>empty_unbinned</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:25](../TurmiteLean/Phase3/GammaGrowthBins.lean#L25). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.empty_unbinned : ∀ (t : Nat → Nat) (k : Nat), ¬TurmiteLean.Phase3.InScaleBin t k none
```

</details>

<details>
<summary><code>inclusive_dimensions_positive</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:27](../TurmiteLean/Phase3/GammaGrowthBins.lean#L27). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.inclusive_dimensions_positive : ∀ (b : TurmiteLean.BoundingBox),
  0 < TurmiteLean.Phase3.inclusiveWidth (some b) ∧ 0 < TurmiteLean.Phase3.inclusiveHeight (some b)
```

</details>

<details>
<summary><code>inclusive_diameter_positive</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:33](../TurmiteLean/Phase3/GammaGrowthBins.lean#L33). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.inclusive_diameter_positive : ∀ (b : TurmiteLean.BoundingBox.OptionalBox),
  b ≠ none → 0 < TurmiteLean.Phase3.inclusiveDiameter b
```

</details>

<details>
<summary><code>below_nonempty</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:38](../TurmiteLean/Phase3/GammaGrowthBins.lean#L38). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
@TurmiteLean.Phase3.below_nonempty : ∀ {a b : TurmiteLean.BoundingBox.OptionalBox},
  a ≠ none → TurmiteLean.BoundingBox.Below a b → b ≠ none
```

</details>

<details>
<summary><code>inclusive_dimensions_monotone</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:41](../TurmiteLean/Phase3/GammaGrowthBins.lean#L41). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.inclusive_dimensions_monotone : ∀ (a b : TurmiteLean.BoundingBox.OptionalBox),
  TurmiteLean.BoundingBox.Below a b →
    TurmiteLean.Phase3.inclusiveWidth a ≤ TurmiteLean.Phase3.inclusiveWidth b ∧
      TurmiteLean.Phase3.inclusiveHeight a ≤ TurmiteLean.Phase3.inclusiveHeight b
```

</details>

<details>
<summary><code>inclusive_diameter_monotone</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:53](../TurmiteLean/Phase3/GammaGrowthBins.lean#L53). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.inclusive_diameter_monotone : ∀ (a b : TurmiteLean.BoundingBox.OptionalBox),
  TurmiteLean.BoundingBox.Below a b → TurmiteLean.Phase3.inclusiveDiameter a ≤ TurmiteLean.Phase3.inclusiveDiameter b
```

</details>

<details>
<summary><code>threshold_mono</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:59](../TurmiteLean/Phase3/GammaGrowthBins.lean#L59). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.threshold_mono : ∀ (t : Nat → Nat),
  (∀ (i j : Nat), i < j → t i < t j) → ∀ (i j : Nat), i ≤ j → t i ≤ t j
```

</details>

<details>
<summary><code>scale_bin_unique</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:65](../TurmiteLean/Phase3/GammaGrowthBins.lean#L65). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.scale_bin_unique : ∀ (t : Nat → Nat),
  (∀ (i j : Nat), i < j → t i < t j) →
    ∀ (b : TurmiteLean.BoundingBox.OptionalBox) (i j : Nat),
      TurmiteLean.Phase3.InScaleBin t i b → TurmiteLean.Phase3.InScaleBin t j b → i = j
```

</details>

<details>
<summary><code>scale_bin_exists_unique</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:74](../TurmiteLean/Phase3/GammaGrowthBins.lean#L74). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.scale_bin_exists_unique : ∀ (t : Nat → Nat),
  t 0 = 1 →
    (∀ (i j : Nat), i < j → t i < t j) →
      (∀ (n : Nat), ∃ k, n < t k) →
        ∀ (b : TurmiteLean.BoundingBox.OptionalBox),
          b ≠ none → ∃ k, TurmiteLean.Phase3.InScaleBin t k b ∧ ∀ (j : Nat), TurmiteLean.Phase3.InScaleBin t j b → j = k
```

</details>

<details>
<summary><code>scale_bin_index_lower_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:86](../TurmiteLean/Phase3/GammaGrowthBins.lean#L86). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.scale_bin_index_lower_iff : ∀ (t : Nat → Nat),
  (∀ (i j : Nat), i < j → t i < t j) →
    ∀ (b : TurmiteLean.BoundingBox.OptionalBox) (l n : Nat),
      TurmiteLean.Phase3.InScaleBin t l b → (n ≤ l ↔ t n ≤ TurmiteLean.Phase3.inclusiveDiameter b)
```

</details>

<details>
<summary><code>scale_bin_reaches_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:96](../TurmiteLean/Phase3/GammaGrowthBins.lean#L96). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.scale_bin_reaches_iff : ∀ (t : Nat → Nat),
  t 0 = 1 →
    (∀ (i j : Nat), i < j → t i < t j) →
      (∀ (n : Nat), ∃ k, n < t k) →
        ∀ (b : TurmiteLean.BoundingBox.OptionalBox),
          b ≠ none →
            ∀ (n : Nat),
              (∃ l, TurmiteLean.Phase3.InScaleBin t l b ∧ n ≤ l) ↔ t n ≤ TurmiteLean.Phase3.inclusiveDiameter b
```

</details>

<details>
<summary><code>bin_equal_iff_threshold</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:106](../TurmiteLean/Phase3/GammaGrowthBins.lean#L106). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.bin_equal_iff_threshold : ∀ (t : Nat → Nat) (k : Nat)
  (base target : TurmiteLean.BoundingBox.OptionalBox),
  TurmiteLean.BoundingBox.Below base target →
    TurmiteLean.Phase3.InScaleBin t k base →
      (TurmiteLean.Phase3.InScaleBin t k target ↔ TurmiteLean.Phase3.inclusiveDiameter target < t (k + 1))
```

</details>

<details>
<summary><code>bin_promoted_iff_threshold</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:112](../TurmiteLean/Phase3/GammaGrowthBins.lean#L112). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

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

</details>

<details>
<summary><code>bin_promotion_increases_diameter</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:125](../TurmiteLean/Phase3/GammaGrowthBins.lean#L125). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.bin_promotion_increases_diameter : ∀ (t : Nat → Nat),
  (∀ (i j : Nat), i < j → t i < t j) →
    ∀ (base target : TurmiteLean.BoundingBox.OptionalBox),
      TurmiteLean.Phase3.BinPromotion t base target →
        TurmiteLean.Phase3.inclusiveDiameter base < TurmiteLean.Phase3.inclusiveDiameter target
```

</details>

<details>
<summary><code>bin_promotion_implies_strict_growth</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:133](../TurmiteLean/Phase3/GammaGrowthBins.lean#L133). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.bin_promotion_implies_strict_growth : ∀ (t : Nat → Nat),
  (∀ (i j : Nat), i < j → t i < t j) →
    ∀ (base target : TurmiteLean.BoundingBox.OptionalBox),
      TurmiteLean.BoundingBox.Below base target →
        TurmiteLean.Phase3.BinPromotion t base target → TurmiteLean.Phase3.StrictBoxGrowth base target
```

</details>

<details>
<summary><code>dyadic_start</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:144](../TurmiteLean/Phase3/GammaGrowthBins.lean#L144). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.dyadic_start : TurmiteLean.Phase3.dyadicThreshold 0 = 1
```

</details>

<details>
<summary><code>dyadic_increasing</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:146](../TurmiteLean/Phase3/GammaGrowthBins.lean#L146). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.dyadic_increasing : ∀ (i j : Nat),
  i < j → TurmiteLean.Phase3.dyadicThreshold i < TurmiteLean.Phase3.dyadicThreshold j
```

</details>

<details>
<summary><code>dyadic_unbounded</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:149](../TurmiteLean/Phase3/GammaGrowthBins.lean#L149). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.dyadic_unbounded : ∀ (n : Nat), ∃ k, n < TurmiteLean.Phase3.dyadicThreshold k
```

</details>

<details>
<summary><code>dyadic_bin_exists_unique</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:151](../TurmiteLean/Phase3/GammaGrowthBins.lean#L151). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.dyadic_bin_exists_unique : ∀ (b : TurmiteLean.BoundingBox.OptionalBox),
  b ≠ none →
    ∃ k,
      TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold k b ∧
        ∀ (j : Nat), TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold j b → j = k
```

</details>

<details>
<summary><code>dyadic_promotion_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:155](../TurmiteLean/Phase3/GammaGrowthBins.lean#L155). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.dyadic_promotion_iff : ∀ (k : Nat) (base target : TurmiteLean.BoundingBox.OptionalBox),
  TurmiteLean.BoundingBox.Below base target →
    TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold k base →
      (TurmiteLean.Phase3.BinPromotion TurmiteLean.Phase3.dyadicThreshold base target ↔
        2 ^ (k + 1) ≤ TurmiteLean.Phase3.inclusiveDiameter target)
```

</details>

<details>
<summary><code>dyadic_one_bin_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:160](../TurmiteLean/Phase3/GammaGrowthBins.lean#L160). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.dyadic_one_bin_iff : ∀ (k : Nat) (base target : TurmiteLean.BoundingBox.OptionalBox),
  TurmiteLean.BoundingBox.Below base target →
    TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold k base →
      TurmiteLean.Phase3.BinPromotion TurmiteLean.Phase3.dyadicThreshold base target →
        (TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold (k + 1) target ↔
          TurmiteLean.Phase3.inclusiveDiameter target < 2 ^ (k + 2))
```

</details>

<details>
<summary><code>dyadic_multiple_bins_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:167](../TurmiteLean/Phase3/GammaGrowthBins.lean#L167). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.dyadic_multiple_bins_iff : ∀ (k : Nat) (target : TurmiteLean.BoundingBox.OptionalBox),
  target ≠ none →
    ((∃ l, TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold l target ∧ k + 2 ≤ l) ↔
      2 ^ (k + 2) ≤ TurmiteLean.Phase3.inclusiveDiameter target)
```

</details>

<details>
<summary><code>same_bin_not_promoted</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:171](../TurmiteLean/Phase3/GammaGrowthBins.lean#L171). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.same_bin_not_promoted : ∀ (t : Nat → Nat),
  (∀ (i j : Nat), i < j → t i < t j) →
    ∀ (k : Nat) (base target : TurmiteLean.BoundingBox.OptionalBox),
      TurmiteLean.Phase3.InScaleBin t k base →
        TurmiteLean.Phase3.InScaleBin t k target → ¬TurmiteLean.Phase3.BinPromotion t base target
```

</details>

<details>
<summary><code>flanking_same_bin_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:183](../TurmiteLean/Phase3/GammaGrowthBins.lean#L183). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.flanking_same_bin_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J =
      TurmiteLean.Phase3.gammaReturnToFinal T F h γ star O →
    ∀ (k : Nat),
      TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold k (TurmiteLean.Phase3.flankingBox T F h J) →
        (TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold k
            (TurmiteLean.Phase3.gammaReturnBox T F h γ star O) ↔
          TurmiteLean.Phase3.inclusiveDiameter (TurmiteLean.Phase3.gammaReturnBox T F h γ star O) < 2 ^ (k + 1))
```

</details>

<details>
<summary><code>flanking_promotion_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaGrowthBins.lean:190](../TurmiteLean/Phase3/GammaGrowthBins.lean#L190). D5b.5b S4. Supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8; MECHANISM lines 17923–17935.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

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

</details>

<details>
<summary><code>GammaPhysicalExamples.finite_native_classification</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:8](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L8). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.finite_native_classification : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {n k : Nat} (point : Fin n → TurmiteLean.Phase2.Interval T F h) (index : TurmiteLean.Phase2.Interval T F h → Fin n),
  (∀ (J : TurmiteLean.Phase2.Interval T F h), point (index J) = J) →
    (∀ (i : Fin n), index (point i) = i) →
      ∀ (next : Fin n → Fin n) (colour : Fin n → Fin k),
        (∀ (i : Fin n), TurmiteLean.Phase2.currentSuccessor T F h U (point i) = point (next i)) →
          (∀ (i : Fin n), colour (next i) = colour i) →
            (∀ (i j : Fin n), colour i = colour j → i = j ∨ next i = j ∨ next (next i) = j ∨ next (next (next i)) = j) →
              ∀ (i j : Fin n), TurmiteLean.Phase2.CurrentIntervalOrbit T F h U (point i) (point j) ↔ colour i = colour j
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_first_returns</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:69](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L69). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_first_returns : ∀ (i : Fin 3) (s : Fin 4),
  TurmiteLean.SegmentExtraction.FirstReturn TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
    (TurmiteLean.ReconstructionExamples.indexedPort TurmiteLean.Phase3.GammaPhysicalExamples.tripleF i s)
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleEndpoint i s)
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleLength i s)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_terminates</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:76](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L76). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates : TurmiteLean.SegmentExtraction.Terminates
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_extracted_matching</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:84](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L84). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_extracted_matching : ∀
  (p : TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.Port),
  (TurmiteLean.SegmentExtraction.matching TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
          TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates).mate
      p =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleComputedMate p
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_entry_label</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:106](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L106). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_entry_label : ∀ (i : Fin 6),
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleLabel (TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry i).val = i
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_entry_cover</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:110](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L110). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_entry_cover : ∀
  (p : TurmiteLean.Phase2.EntryPort TurmiteLean.Phase3.GammaPhysicalExamples.tripleF),
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry (TurmiteLean.Phase3.GammaPhysicalExamples.tripleLabel p.val) = p
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_index_at</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:122](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L122). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_index_at : ∀ (T : TurmiteLean.Configuration)
  (h : TurmiteLean.SegmentExtraction.Terminates T TurmiteLean.Phase3.GammaPhysicalExamples.tripleF) (i : Fin 6),
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleIndex T h
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval T h i) =
    i
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_interval_cover</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:126](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L126). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_interval_cover : ∀ (T : TurmiteLean.Configuration)
  (h : TurmiteLean.SegmentExtraction.Terminates T TurmiteLean.Phase3.GammaPhysicalExamples.tripleF)
  (J : TurmiteLean.Phase2.Interval T TurmiteLean.Phase3.GammaPhysicalExamples.tripleF h),
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval T h
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleIndex T h J) =
    J
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_successor_from_physical_pairing</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:138](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L138). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_successor_from_physical_pairing : ∀ (T : TurmiteLean.Configuration)
  (h : TurmiteLean.SegmentExtraction.Terminates T TurmiteLean.Phase3.GammaPhysicalExamples.tripleF),
  (∀ (p : TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.Port),
      (TurmiteLean.SegmentExtraction.matching T TurmiteLean.Phase3.GammaPhysicalExamples.tripleF h).mate p =
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleComputedMate p) →
    ∀ (U : TurmiteLean.Configuration) (next : Fin 6 → Fin 6),
      (∀ (i : Fin 6),
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleComputedMate
              ((TurmiteLean.SequentialRepairing.localMatching U TurmiteLean.Phase3.GammaPhysicalExamples.tripleF).mate
                (TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry i).val) =
            (TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry (next i)).val) →
        ∀ (i : Fin 6),
          TurmiteLean.Phase2.currentSuccessor T TurmiteLean.Phase3.GammaPhysicalExamples.tripleF h U
              (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval T h i) =
            TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval T h (next i)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_old_successor</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:151](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L151). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_old_successor : ∀ (i : Fin 6),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates i) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleOldNext i)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_final_successor</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:155](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L155). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_final_successor : ∀ (i : Fin 6),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.switchConfiguration
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld)
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates i) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleFinalNext i)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_old_orbits</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:159](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L159). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_old_orbits : ∀ (i j : Fin 6),
  TurmiteLean.Phase2.CurrentIntervalOrbit TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates i)
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates j) ↔
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleParity i = TurmiteLean.Phase3.GammaPhysicalExamples.tripleParity j
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_owner_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:167](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L167). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_owner_iff : ∀ (i : Fin 6),
  TurmiteLean.Phase3.ownerOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
          TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates i) =
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma ↔
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleParity i = 0
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_site_entries</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:178](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L178). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_site_entries : ∀ (i : Fin 3),
  TurmiteLean.Phase2.cellFirstEntry TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell i) =
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleGammaLabel i) ∧
    TurmiteLean.Phase2.cellSecondEntry TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell i) =
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanionLabel i)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_single_cell</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:184](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L184). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_single_cell : ∀ (i : Fin 3),
  TurmiteLean.Phase3.SinglePredicate TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell i)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_cell_cover</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:197](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L197). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_cell_cover : ∀
  (x : TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.CellIn),
  ∃ i, TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell i = x
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_star</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:200](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L200). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_star : TurmiteLean.Phase3.Star
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
  TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_single_roles</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:214](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L214). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_single_roles : ∀ (i : Fin 3),
  TurmiteLean.Phase3.gammaVisit TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma (TurmiteLean.Phase3.GammaPhysicalExamples.tripleSingle i) =
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleGammaLabel i) ∧
    TurmiteLean.Phase3.companionVisit TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma (TurmiteLean.Phase3.GammaPhysicalExamples.tripleSingle i) =
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanionLabel i)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_companion_at_site</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:231](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L231). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_companion_at_site : ∀ (i : Fin 3),
  TurmiteLean.Phase3.companionOf TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma (TurmiteLean.Phase3.GammaPhysicalExamples.tripleSingle i) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanion
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_companion_outgoing</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:243](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L243). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_companion_outgoing : ∀ (i : Fin 3),
  TurmiteLean.Phase3.outgoingOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanionLabel i)) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanionLabel
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleNextSite i))
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_site_rotation</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:248](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L248). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_site_rotation : ∀ (i : Fin 3),
  (TurmiteLean.Phase3.companionSiteRotation TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma TurmiteLean.Phase3.GammaPhysicalExamples.triple_star
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanion).toFun
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanionSite i) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanionSite
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleNextSite i)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_sites_one_two_distinct</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:261](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L261). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_sites_one_two_distinct : TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanionSite
    1 ≠
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanionSite 2
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_rotation_forward_inverse_differ</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:267](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L267). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_rotation_forward_inverse_differ : (TurmiteLean.Phase3.companionSiteRotation
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
        TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma
        TurmiteLean.Phase3.GammaPhysicalExamples.triple_star
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanion).toFun
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanionSite 0) ≠
  (TurmiteLean.Phase3.companionSiteRotation TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma TurmiteLean.Phase3.GammaPhysicalExamples.triple_star
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanion).invFun
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanionSite 0)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_final_orbits</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:281](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L281). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_final_orbits : ∀ (i j : Fin 6),
  TurmiteLean.Phase2.CurrentIntervalOrbit TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.switchConfiguration
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld)
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates i)
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates j) ↔
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleFinalColour i =
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleFinalColour j
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_three_final_native_orbits</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:286](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L286). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_three_final_native_orbits : TurmiteLean.HasCardinality
  (TurmiteLean.Phase2.CurrentIntervalOrbitClass TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.switchConfiguration
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld))
  3
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_three_actual_final_curves</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:300](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L300). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_three_actual_final_curves : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.AffectedComponents
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.switchConfiguration
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld))
  3
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_agrees</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:307](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L307). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_agrees : TurmiteLean.SequentialRepairing.AgreeOutside
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_terminates</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:311](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L311). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates : TurmiteLean.SegmentExtraction.Terminates
  TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_first_returns</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:314](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L314). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_first_returns : ∀ (i : Fin 3) (s : Fin 4),
  TurmiteLean.SegmentExtraction.FirstReturn TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
    (TurmiteLean.ReconstructionExamples.indexedPort TurmiteLean.Phase3.GammaPhysicalExamples.tripleF i s)
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleEndpoint i s)
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleLength i s)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_extracted_matching</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:318](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L318). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_extracted_matching : ∀
  (p : TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.Port),
  (TurmiteLean.SegmentExtraction.matching TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates).mate
      p =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleComputedMate p
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_old_successor</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:330](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L330). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_old_successor : ∀ (i : Fin 6),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates i) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOldNext i)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_self_successor</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:334](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L334). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_self_successor : ∀ (i : Fin 6),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.SequentialRepairing.toggle TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell 0).val)
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates i) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSelfNext i)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_old_orbits</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:338](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L338). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_old_orbits : ∀ (i j : Fin 6),
  TurmiteLean.Phase2.CurrentIntervalOrbit TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates i)
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates j) ↔
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOldColour i =
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOldColour j
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_self_orbits</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:343](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L343). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_self_orbits : ∀ (i j : Fin 6),
  TurmiteLean.Phase2.CurrentIntervalOrbit TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.SequentialRepairing.toggle TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell 0).val)
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates i)
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates j) ↔
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSelfColour i =
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSelfColour j
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_owner_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:351](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L351). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_owner_iff : ∀ (i : Fin 6),
  TurmiteLean.Phase3.ownerOld TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates i) =
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma ↔
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOldColour i = 0
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_site_first_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:358](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L358). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_site_first_iff : ∀ (i : Fin 3),
  TurmiteLean.Phase3.ownerOld TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        (TurmiteLean.Phase3.siteInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
          (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell i) false) =
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma ↔
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOldColour
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleGammaLabel i) =
      0
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_site_second_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:364](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L364). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_site_second_iff : ∀ (i : Fin 3),
  TurmiteLean.Phase3.ownerOld TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        (TurmiteLean.Phase3.siteInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
          (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell i) true) =
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma ↔
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOldColour
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanionLabel i) =
      0
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_star</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:370](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L370). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star : TurmiteLean.Phase3.Star
  TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
  TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_self_cell_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:377](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L377). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_self_cell_iff : ∀ (i : Fin 3),
  TurmiteLean.Phase3.SelfPredicate TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell i) ↔
    i = 0
```

</details>

<details>
<summary><code>GammaPhysicalExamples.all_f_cells_triple</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:383](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L383). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.all_f_cells_triple : TurmiteLean.Phase3.allFCells
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF =
  [TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell 0, TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell 1,
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell 2]
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_self_selection</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:385](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L385). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_self_selection : (TurmiteLean.Phase3.selfSelection
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma).sites =
  [TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell 0]
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_self_configuration</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:389](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L389). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_self_configuration : TurmiteLean.Phase3.selfConfiguration
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
    TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma =
  TurmiteLean.SequentialRepairing.toggle TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell 0).val
```

</details>

<details>
<summary><code>GammaPhysicalExamples.triple_opposite_table</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:398](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L398). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.triple_opposite_table : ∀ (i : Fin 6),
  TurmiteLean.Phase2.oppositeEntry TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry i) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry (TurmiteLean.Phase3.GammaPhysicalExamples.tripleOpposite i)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_outgoing_two</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:402](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L402). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_outgoing_two : TurmiteLean.Phase3.outgoingOld
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
    TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry 2) =
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 5
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_outgoing_four</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:405](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L405). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_outgoing_four : TurmiteLean.Phase3.outgoingOld
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
    TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry 4) =
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 1
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_companion_flanks</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:408](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L408). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_companion_flanks : TurmiteLean.Phase3.leftOldFlank
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 5) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 3 ∧
  TurmiteLean.Phase3.rightOldFlank TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 5) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 1
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_flank_pieces_distinct</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:424](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L424). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_flank_pieces_distinct : TurmiteLean.Phase3.pieceOf
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
    TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
    (TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGammaInterval 3 ⋯) ≠
  TurmiteLean.Phase3.pieceOf TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
    (TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGammaInterval 1 ⋯)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_outgoing_end_factor_moves</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:432](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L432). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_outgoing_end_factor_moves : TurmiteLean.Phase2.intervalEndSwitch
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell 0)
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 0) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 1 ∧
  TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 0 ≠
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates 1
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_single_y</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:442](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L442). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_single_y : TurmiteLean.Phase3.SinglePredicate
  TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
  TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
  (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell 1)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_single_z</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:445](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L445). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_single_z : TurmiteLean.Phase3.SinglePredicate
  TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
  TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
  (TurmiteLean.Phase3.GammaPhysicalExamples.tripleCell 2)
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_single_roles</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:455](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L455). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_single_roles : TurmiteLean.Phase3.gammaVisit
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleY =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry 3 ∧
  TurmiteLean.Phase3.companionVisit TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleY =
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry 2 ∧
    TurmiteLean.Phase3.gammaVisit TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
          TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
          TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleZ =
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry 4 ∧
      TurmiteLean.Phase3.companionVisit TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
          TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
          TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleZ =
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry 5
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_companion_sites</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:474](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L474). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_companion_sites : TurmiteLean.Phase3.companionOf
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleY =
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceCompanion ∧
  TurmiteLean.Phase3.companionOf TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleZ =
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceCompanion
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_incoming_labels</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:491](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L491). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_incoming_labels : TurmiteLean.Phase3.gammaIncoming
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleY =
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGammaInterval 3 ⋯ ∧
  TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleZ =
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGammaInterval 4 ⋯ ∧
    TurmiteLean.Phase3.gammaOutgoing TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleZ =
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGammaInterval 1 ⋯
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_site_pieces_distinct</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:510](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L510). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_site_pieces_distinct : TurmiteLean.Phase3.sitePiece
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
    TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleY ≠
  TurmiteLean.Phase3.sitePiece TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleZ
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_non_unary_edge</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:518](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L518). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_non_unary_edge : TurmiteLean.Phase3.PieceIncidence
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
    TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
    (TurmiteLean.Phase3.sitePiece TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleY)
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceCompanion ∧
  TurmiteLean.Phase3.PieceIncidence TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
      (TurmiteLean.Phase3.sitePiece TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleZ)
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceCompanion ∧
    TurmiteLean.Phase3.sitePiece TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleY ≠
      TurmiteLean.Phase3.sitePiece TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleZ
```

</details>

<details>
<summary><code>GammaPhysicalExamples.two_piece_site_component_connected</code></summary>

Source: [TurmiteLean/Phase3/GammaPhysicalExamples.lean:524](../TurmiteLean/Phase3/GammaPhysicalExamples.lean#L524). D5b.4b G3. Supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4; MECHANISM lines 17880–17932.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_site_component_connected : TurmiteLean.Phase3.PieceConnected
  TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
  TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
  (TurmiteLean.Phase3.sitePiece TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleY)
  (TurmiteLean.Phase3.sitePiece TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleZ)
```

</details>

<details>
<summary><code>all_f_cells_nodup</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:10](../TurmiteLean/Phase3/GammaPieces.lean#L10). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.all_f_cells_nodup : ∀ (F : TurmiteLean.ExchangedCells), (TurmiteLean.Phase3.allFCells F).Nodup
```

</details>

<details>
<summary><code>all_f_cells_mem</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:13](../TurmiteLean/Phase3/GammaPieces.lean#L13). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.all_f_cells_mem : ∀ (F : TurmiteLean.ExchangedCells) (x : F.CellIn),
  x ∈ TurmiteLean.Phase3.allFCells F
```

</details>

<details>
<summary><code>self_selection_mem</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:24](../TurmiteLean/Phase3/GammaPieces.lean#L24). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_selection_mem : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (x : F.CellIn),
  x ∈ (TurmiteLean.Phase3.selfSelection T F h γ).sites ↔ TurmiteLean.Phase3.SelfPredicate T F h γ x
```

</details>

<details>
<summary><code>self_factor_owner</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:31](../TurmiteLean/Phase3/GammaPieces.lean#L31). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_factor_owner : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (x : F.CellIn),
  TurmiteLean.Phase3.SelfPredicate T F h γ x →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.intervalEndSwitch T F h x J) =
        TurmiteLean.Phase3.ownerOld T F h J
```

</details>

<details>
<summary><code>self_factor_non_gamma_fixed</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:48](../TurmiteLean/Phase3/GammaPieces.lean#L48). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_factor_non_gamma_fixed : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (x : F.CellIn),
  TurmiteLean.Phase3.SelfPredicate T F h γ x →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.ownerOld T F h J ≠ γ → TurmiteLean.Phase2.intervalEndSwitch T F h x J = J
```

</details>

<details>
<summary><code>self_product_owner</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:56](../TurmiteLean/Phase3/GammaPieces.lean#L56). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_product_owner : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (xs : List F.CellIn),
  (∀ (x : F.CellIn), x ∈ xs → TurmiteLean.Phase3.SelfPredicate T F h γ x) →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.endSwitchProduct T F h (List.map Subtype.val xs) J) =
        TurmiteLean.Phase3.ownerOld T F h J
```

</details>

<details>
<summary><code>self_product_non_gamma_fixed</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:65](../TurmiteLean/Phase3/GammaPieces.lean#L65). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_product_non_gamma_fixed : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (xs : List F.CellIn),
  (∀ (x : F.CellIn), x ∈ xs → TurmiteLean.Phase3.SelfPredicate T F h γ x) →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.ownerOld T F h J ≠ γ →
        TurmiteLean.Phase2.endSwitchProduct T F h (List.map Subtype.val xs) J = J
```

</details>

<details>
<summary><code>self_owner_successor</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:74](../TurmiteLean/Phase3/GammaPieces.lean#L74). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_owner_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h
      (TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J) =
    TurmiteLean.Phase3.ownerOld T F h J
```

</details>

<details>
<summary><code>self_owner_predecessor</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:80](../TurmiteLean/Phase3/GammaPieces.lean#L80). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_owner_predecessor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h
      (TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J) =
    TurmiteLean.Phase3.ownerOld T F h J
```

</details>

<details>
<summary><code>self_gamma_preserved</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:86](../TurmiteLean/Phase3/GammaPieces.lean#L86). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_gamma_preserved : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h
        (TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J) =
      γ ↔
    TurmiteLean.Phase3.ownerOld T F h J = γ
```

</details>

<details>
<summary><code>self_gamma_inverse_preserved</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:90](../TurmiteLean/Phase3/GammaPieces.lean#L90). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_gamma_inverse_preserved : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h
        (TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J) =
      γ ↔
    TurmiteLean.Phase3.ownerOld T F h J = γ
```

</details>

<details>
<summary><code>self_non_gamma_rotation_unchanged</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:94](../TurmiteLean/Phase3/GammaPieces.lean#L94). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_non_gamma_rotation_unchanged : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h J ≠ γ →
    TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J =
      TurmiteLean.Phase2.currentSuccessor T F h T J
```

</details>

<details>
<summary><code>self_non_gamma_inverse_unchanged</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:100](../TurmiteLean/Phase3/GammaPieces.lean#L100). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_non_gamma_inverse_unchanged : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h J ≠ γ →
    TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J =
      TurmiteLean.Phase2.currentPredecessor T F h T J
```

</details>

<details>
<summary><code>gamma_restriction_left_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:123](../TurmiteLean/Phase3/GammaPieces.lean#L123). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_restriction_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.gammaRestriction T F h γ).invFun ((TurmiteLean.Phase3.gammaRestriction T F h γ).toFun J) = J
```

</details>

<details>
<summary><code>gamma_restriction_right_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:127](../TurmiteLean/Phase3/GammaPieces.lean#L127). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_restriction_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.gammaRestriction T F h γ).toFun ((TurmiteLean.Phase3.gammaRestriction T F h γ).invFun J) = J
```

</details>

<details>
<summary><code>self_owner_power</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:131](../TurmiteLean/Phase3/GammaPieces.lean#L131). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_owner_power : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (n : Nat)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h
      (TurmiteLean.Phase2.currentIntervalPower T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) n J) =
    TurmiteLean.Phase3.ownerOld T F h J
```

</details>

<details>
<summary><code>self_native_owner</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:137](../TurmiteLean/Phase3/GammaPieces.lean#L137). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_native_owner : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {J K : TurmiteLean.Phase2.Interval T F h},
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J K →
    TurmiteLean.Phase3.ownerOld T F h J = TurmiteLean.Phase3.ownerOld T F h K
```

</details>

<details>
<summary><code>self_non_gamma_power</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:143](../TurmiteLean/Phase3/GammaPieces.lean#L143). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_non_gamma_power : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (n : Nat)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h J ≠ γ →
    TurmiteLean.Phase2.currentIntervalPower T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) n J =
      TurmiteLean.Phase2.currentIntervalPower T F h T n J
```

</details>

<details>
<summary><code>self_non_gamma_native_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:154](../TurmiteLean/Phase3/GammaPieces.lean#L154). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_non_gamma_native_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J K : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h J ≠ γ →
    TurmiteLean.Phase3.ownerOld T F h K ≠ γ →
      (TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J K ↔
        TurmiteLean.Phase2.CurrentIntervalOrbit T F h T J K)
```

</details>

<details>
<summary><code>gamma_piece_power_val</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:170](../TurmiteLean/Phase3/GammaPieces.lean#L170). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_piece_power_val : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (n : Nat)
  (J : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.gammaPiecePower T F h γ n J).val =
    TurmiteLean.Phase2.currentIntervalPower T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) n J.val
```

</details>

<details>
<summary><code>gamma_piece_native_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:182](../TurmiteLean/Phase3/GammaPieces.lean#L182). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_piece_native_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J K : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.GammaPieceOrbit T F h γ J K ↔
    TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J.val K.val
```

</details>

<details>
<summary><code>gamma_piece_orbit_refl</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:192](../TurmiteLean/Phase3/GammaPieces.lean#L192). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_piece_orbit_refl : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase3.GammaInterval T F h γ), TurmiteLean.Phase3.GammaPieceOrbit T F h γ J J
```

</details>

<details>
<summary><code>gamma_piece_orbit_symm</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:194](../TurmiteLean/Phase3/GammaPieces.lean#L194). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_piece_orbit_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {J K : TurmiteLean.Phase3.GammaInterval T F h γ},
  TurmiteLean.Phase3.GammaPieceOrbit T F h γ J K → TurmiteLean.Phase3.GammaPieceOrbit T F h γ K J
```

</details>

<details>
<summary><code>gamma_piece_orbit_trans</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:199](../TurmiteLean/Phase3/GammaPieces.lean#L199). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_piece_orbit_trans : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {J K L : TurmiteLean.Phase3.GammaInterval T F h γ},
  TurmiteLean.Phase3.GammaPieceOrbit T F h γ J K →
    TurmiteLean.Phase3.GammaPieceOrbit T F h γ K L → TurmiteLean.Phase3.GammaPieceOrbit T F h γ J L
```

</details>

<details>
<summary><code>gamma_piece_class_eq_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:211](../TurmiteLean/Phase3/GammaPieces.lean#L211). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_piece_class_eq_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J K : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.pieceOf T F h γ J = TurmiteLean.Phase3.pieceOf T F h γ K ↔
    TurmiteLean.Phase3.GammaPieceOrbit T F h γ J K
```

</details>

<details>
<summary><code>marked_old_representative</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:215](../TurmiteLean/Phase3/GammaPieces.lean#L215). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.marked_old_representative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (K : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  ∃ J, TurmiteLean.Phase3.ownerOld T F h J = K
```

</details>

<details>
<summary><code>gamma_piece_nonempty</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:219](../TurmiteLean/Phase3/GammaPieces.lean#L219). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_piece_nonempty : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h), ∃ _P, True
```

</details>

<details>
<summary><code>gamma_piece_full_injective</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:239](../TurmiteLean/Phase3/GammaPieces.lean#L239). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_piece_full_injective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {P Q : TurmiteLean.Phase3.GammaPiece T F h γ},
  TurmiteLean.Phase3.gammaPieceToFull T F h γ P = TurmiteLean.Phase3.gammaPieceToFull T F h γ Q → P = Q
```

</details>

<details>
<summary><code>gamma_piece_full_surjective</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:249](../TurmiteLean/Phase3/GammaPieces.lean#L249). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_piece_full_surjective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (O : TurmiteLean.Phase3.GammaFullOrbit T F h γ), ∃ P, TurmiteLean.Phase3.gammaPieceToFull T F h γ P = O
```

</details>

<details>
<summary><code>gamma_full_no_mixing</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:257](../TurmiteLean/Phase3/GammaPieces.lean#L257). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_full_no_mixing : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (O : TurmiteLean.Phase3.GammaFullOrbit T F h γ) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J = O.val →
    TurmiteLean.Phase3.ownerOld T F h J = γ
```

</details>

<details>
<summary><code>self_interval_classify_respects</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:267](../TurmiteLean/Phase3/GammaPieces.lean#L267). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_interval_classify_respects : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {J K : TurmiteLean.Phase2.Interval T F h},
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J K →
    TurmiteLean.Phase3.selfIntervalClassify T F h γ J = TurmiteLean.Phase3.selfIntervalClassify T F h γ K
```

</details>

<details>
<summary><code>self_classify_gamma</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:285](../TurmiteLean/Phase3/GammaPieces.lean#L285). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_classify_gamma : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.selfOrbitClassify T F h γ
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J.val) =
    Sum.inl (TurmiteLean.Phase3.pieceOf T F h γ J)
```

</details>

<details>
<summary><code>self_classify_companion_interval</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:292](../TurmiteLean/Phase3/GammaPieces.lean#L292). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_classify_companion_interval : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase2.Interval T F h) (nonGamma : TurmiteLean.Phase3.ownerOld T F h J ≠ γ),
  TurmiteLean.Phase3.selfOrbitClassify T F h γ
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J) =
    Sum.inr ⟨TurmiteLean.Phase3.ownerOld T F h J, nonGamma⟩
```

</details>

<details>
<summary><code>self_classify_injective</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:299](../TurmiteLean/Phase3/GammaPieces.lean#L299). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_classify_injective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {O P : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)},
  TurmiteLean.Phase3.selfOrbitClassify T F h γ O = TurmiteLean.Phase3.selfOrbitClassify T F h γ P → O = P
```

</details>

<details>
<summary><code>self_classify_surjective</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:320](../TurmiteLean/Phase3/GammaPieces.lean#L320). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_classify_surjective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (S : TurmiteLean.Phase3.GammaPiece T F h γ ⊕ TurmiteLean.Phase3.Companion T F h γ),
  ∃ O, TurmiteLean.Phase3.selfOrbitClassify T F h γ O = S
```

</details>

<details>
<summary><code>self_classify_piece</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:341](../TurmiteLean/Phase3/GammaPieces.lean#L341). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_classify_piece : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (P : TurmiteLean.Phase3.GammaPiece T F h γ),
  TurmiteLean.Phase3.selfOrbitClassify T F h γ (TurmiteLean.Phase3.gammaPieceInSelf T F h γ P) = Sum.inl P
```

</details>

<details>
<summary><code>self_classify_companion</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:346](../TurmiteLean/Phase3/GammaPieces.lean#L346). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_classify_companion : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (K : TurmiteLean.Phase3.Companion T F h γ),
  TurmiteLean.Phase3.selfOrbitClassify T F h γ (TurmiteLean.Phase3.companionInSelf T F h γ K) = Sum.inr K
```

</details>

<details>
<summary><code>self_piece_injective</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:350](../TurmiteLean/Phase3/GammaPieces.lean#L350). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_piece_injective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {P Q : TurmiteLean.Phase3.GammaPiece T F h γ},
  TurmiteLean.Phase3.gammaPieceInSelf T F h γ P = TurmiteLean.Phase3.gammaPieceInSelf T F h γ Q → P = Q
```

</details>

<details>
<summary><code>self_companion_injective</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:356](../TurmiteLean/Phase3/GammaPieces.lean#L356). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_companion_injective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {K L : TurmiteLean.Phase3.Companion T F h γ},
  TurmiteLean.Phase3.companionInSelf T F h γ K = TurmiteLean.Phase3.companionInSelf T F h γ L → K = L
```

</details>

<details>
<summary><code>self_piece_companion_distinct</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:362](../TurmiteLean/Phase3/GammaPieces.lean#L362). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_piece_companion_distinct : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (P : TurmiteLean.Phase3.GammaPiece T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ),
  TurmiteLean.Phase3.gammaPieceInSelf T F h γ P ≠ TurmiteLean.Phase3.companionInSelf T F h γ K
```

</details>

<details>
<summary><code>self_companion_class</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:369](../TurmiteLean/Phase3/GammaPieces.lean#L369). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_companion_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase2.Interval T F h) (nonGamma : TurmiteLean.Phase3.ownerOld T F h J ≠ γ),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J =
    TurmiteLean.Phase3.companionInSelf T F h γ ⟨TurmiteLean.Phase3.ownerOld T F h J, nonGamma⟩
```

</details>

<details>
<summary><code>self_order_perm</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:375](../TurmiteLean/Phase3/GammaPieces.lean#L375). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_order_perm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (A : TurmiteLean.Phase3.SiteSelection F),
  (∀ (x : F.CellIn), x ∈ A.sites ↔ TurmiteLean.Phase3.SelfPredicate T F h γ x) →
    A.sites.Perm (TurmiteLean.Phase3.selfSelection T F h γ).sites
```

</details>

<details>
<summary><code>self_permutation_order_independent</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:380](../TurmiteLean/Phase3/GammaPieces.lean#L380). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_permutation_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (A : TurmiteLean.Phase3.SiteSelection F),
  (∀ (x : F.CellIn), x ∈ A.sites ↔ TurmiteLean.Phase3.SelfPredicate T F h γ x) →
    TurmiteLean.Phase2.currentSegmentPermutation T F h (TurmiteLean.Phase3.selectedConfiguration T A) =
      TurmiteLean.Phase2.currentSegmentPermutation T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
```

</details>

<details>
<summary><code>current_equal_permutation_power</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:385](../TurmiteLean/Phase3/GammaPieces.lean#L385). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.current_equal_permutation_power : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) {U V : TurmiteLean.Configuration},
  TurmiteLean.Phase2.currentSegmentPermutation T F h U = TurmiteLean.Phase2.currentSegmentPermutation T F h V →
    ∀ (n : Nat) (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.currentIntervalPower T F h U n J = TurmiteLean.Phase2.currentIntervalPower T F h V n J
```

</details>

<details>
<summary><code>self_order_native_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:394](../TurmiteLean/Phase3/GammaPieces.lean#L394). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_order_native_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (A : TurmiteLean.Phase3.SiteSelection F),
  (∀ (x : F.CellIn), x ∈ A.sites ↔ TurmiteLean.Phase3.SelfPredicate T F h γ x) →
    ∀ (J K : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selectedConfiguration T A) J K ↔
        TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J K
```

</details>

<details>
<summary><code>gamma_piece_order_partition</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:404](../TurmiteLean/Phase3/GammaPieces.lean#L404). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_piece_order_partition : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (A : TurmiteLean.Phase3.SiteSelection F),
  (∀ (x : F.CellIn), x ∈ A.sites ↔ TurmiteLean.Phase3.SelfPredicate T F h γ x) →
    ∀ (J K : TurmiteLean.Phase3.GammaInterval T F h γ),
      TurmiteLean.Phase3.pieceOf T F h γ J = TurmiteLean.Phase3.pieceOf T F h γ K ↔
        TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selectedConfiguration T A) J.val K.val
```

</details>

<details>
<summary><code>gamma_piece_finite</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:410](../TurmiteLean/Phase3/GammaPieces.lean#L410). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_piece_finite : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.FinitePorts (TurmiteLean.Phase3.GammaPiece T F h γ)
```

</details>

<details>
<summary><code>companion_finite</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:415](../TurmiteLean/Phase3/GammaPieces.lean#L415). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_finite : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.FinitePorts (TurmiteLean.Phase3.Companion T F h γ)
```

</details>

<details>
<summary><code>self_selection_nil</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:418](../TurmiteLean/Phase3/GammaPieces.lean#L418). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_selection_nil : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  (∀ (x : F.CellIn), ¬TurmiteLean.Phase3.SelfPredicate T F h γ x) →
    (TurmiteLean.Phase3.selfSelection T F h γ).sites = []
```

</details>

<details>
<summary><code>self_configuration_empty</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:424](../TurmiteLean/Phase3/GammaPieces.lean#L424). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_configuration_empty : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  (∀ (x : F.CellIn), ¬TurmiteLean.Phase3.SelfPredicate T F h γ x) → TurmiteLean.Phase3.selfConfiguration T F h γ = T
```

</details>

<details>
<summary><code>gamma_no_self_one_piece</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:429](../TurmiteLean/Phase3/GammaPieces.lean#L429). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_no_self_one_piece : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  (∀ (x : F.CellIn), ¬TurmiteLean.Phase3.SelfPredicate T F h γ x) →
    ∀ (P Q : TurmiteLean.Phase3.GammaPiece T F h γ), P = Q
```

</details>

<details>
<summary><code>gamma_no_self_cardinality</code></summary>

Source: [TurmiteLean/Phase3/GammaPieces.lean:439](../TurmiteLean/Phase3/GammaPieces.lean#L439). D5b.4b G2. Supporting P4(i) actual Self-only configuration/native pieces; referee4 §4; MECHANISM lines 17900–17922.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; no cut-only assumption; STAR only in exact type. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_no_self_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  (∀ (x : F.CellIn), ¬TurmiteLean.Phase3.SelfPredicate T F h γ x) →
    TurmiteLean.HasCardinality (TurmiteLean.Phase3.GammaPiece T F h γ) 1
```

</details>

<details>
<summary><code>final_non_gamma_neighbours</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:8](../TurmiteLean/Phase3/GammaReturn.lean#L8). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_non_gamma_neighbours : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.ownerOld T F h J ≠ γ →
        TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J) = γ ∧
          TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.currentPredecessor T F h (F.switchConfiguration T) J) =
            γ
```

</details>

<details>
<summary><code>final_no_consecutive_non_gamma</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:20](../TurmiteLean/Phase3/GammaReturn.lean#L20). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_no_consecutive_non_gamma : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.ownerOld T F h J ≠ γ →
        ¬TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J) ≠ γ
```

</details>

<details>
<summary><code>gamma_return_time_bounds</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:34](../TurmiteLean/Phase3/GammaReturn.lean#L34). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_time_bounds : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  1 ≤ TurmiteLean.Phase3.gammaReturnTime T F h γ I ∧ TurmiteLean.Phase3.gammaReturnTime T F h γ I ≤ 2
```

</details>

<details>
<summary><code>gamma_return_backward_time_bounds</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:39](../TurmiteLean/Phase3/GammaReturn.lean#L39). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_backward_time_bounds : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  1 ≤ TurmiteLean.Phase3.gammaReturnBackwardTime T F h γ I ∧ TurmiteLean.Phase3.gammaReturnBackwardTime T F h γ I ≤ 2
```

</details>

<details>
<summary><code>gamma_return_forward_one</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:63](../TurmiteLean/Phase3/GammaReturn.lean#L63). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_forward_one : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ)
  (hit :
    TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) I.val) = γ),
  TurmiteLean.Phase3.gammaReturnForward T F h γ star I =
    ⟨TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) I.val, hit⟩
```

</details>

<details>
<summary><code>gamma_return_forward_two</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:69](../TurmiteLean/Phase3/GammaReturn.lean#L69). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_forward_two : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) I.val) ≠ γ →
    (TurmiteLean.Phase3.gammaReturnForward T F h γ star I).val =
      TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T)
        (TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) I.val)
```

</details>

<details>
<summary><code>gamma_return_backward_one</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:76](../TurmiteLean/Phase3/GammaReturn.lean#L76). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_backward_one : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ)
  (hit :
    TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.currentPredecessor T F h (F.switchConfiguration T) I.val) =
      γ),
  TurmiteLean.Phase3.gammaReturnBackward T F h γ star I =
    ⟨TurmiteLean.Phase2.currentPredecessor T F h (F.switchConfiguration T) I.val, hit⟩
```

</details>

<details>
<summary><code>gamma_return_backward_two</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:82](../TurmiteLean/Phase3/GammaReturn.lean#L82). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_backward_two : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.currentPredecessor T F h (F.switchConfiguration T) I.val) ≠ γ →
    (TurmiteLean.Phase3.gammaReturnBackward T F h γ star I).val =
      TurmiteLean.Phase2.currentPredecessor T F h (F.switchConfiguration T)
        (TurmiteLean.Phase2.currentPredecessor T F h (F.switchConfiguration T) I.val)
```

</details>

<details>
<summary><code>gamma_return_left_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:89](../TurmiteLean/Phase3/GammaReturn.lean#L89). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnBackward T F h γ star (TurmiteLean.Phase3.gammaReturnForward T F h γ star I) = I
```

</details>

<details>
<summary><code>gamma_return_right_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:116](../TurmiteLean/Phase3/GammaReturn.lean#L116). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnForward T F h γ star (TurmiteLean.Phase3.gammaReturnBackward T F h γ star I) = I
```

</details>

<details>
<summary><code>gamma_return_forward_value</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:149](../TurmiteLean/Phase3/GammaReturn.lean#L149). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_forward_value : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  ((TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun I).val =
    TurmiteLean.Phase2.currentIntervalPower T F h (F.switchConfiguration T)
      (TurmiteLean.Phase3.gammaReturnTime T F h γ I) I.val
```

</details>

<details>
<summary><code>gamma_return_backward_value</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:163](../TurmiteLean/Phase3/GammaReturn.lean#L163). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_backward_value : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  ((TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).invFun I).val =
    TurmiteLean.Phase3.gammaFinalBackwardPower T F h (TurmiteLean.Phase3.gammaReturnBackwardTime T F h γ I) I.val
```

</details>

<details>
<summary><code>gamma_return_first_positive</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:173](../TurmiteLean/Phase3/GammaReturn.lean#L173). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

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

</details>

<details>
<summary><code>gamma_return_backward_first_positive</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:189](../TurmiteLean/Phase3/GammaReturn.lean#L189). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_backward_first_positive : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ),
      TurmiteLean.Phase3.ownerOld T F h
            (TurmiteLean.Phase3.gammaFinalBackwardPower T F h (TurmiteLean.Phase3.gammaReturnBackwardTime T F h γ I)
              I.val) =
          γ ∧
        ∀ (k : Nat),
          0 < k →
            k < TurmiteLean.Phase3.gammaReturnBackwardTime T F h γ I →
              TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase3.gammaFinalBackwardPower T F h k I.val) ≠ γ
```

</details>

<details>
<summary><code>gamma_return_from_one_step</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:205](../TurmiteLean/Phase3/GammaReturn.lean#L205). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_from_one_step : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I J : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) I.val = J.val →
    (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun I = J
```

</details>

<details>
<summary><code>gamma_return_from_two_steps</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:211](../TurmiteLean/Phase3/GammaReturn.lean#L211). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_from_two_steps : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I J : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) I.val) ≠ γ →
    TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T)
          (TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) I.val) =
        J.val →
      (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun I = J
```

</details>

<details>
<summary><code>final_orbit_meets_gamma</code></summary>

Source: [TurmiteLean/Phase3/GammaReturn.lean:217](../TurmiteLean/Phase3/GammaReturn.lean#L217). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_orbit_meets_gamma : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T)),
      ∃ I, TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) I.val = O
```

</details>

<details>
<summary><code>interval_contribution_box_exact</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:11](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L11). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interval_contribution_box_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase3.IntervalCellContribution T F h J)
    (TurmiteLean.Phase3.intervalContributionBox T F h J)
```

</details>

<details>
<summary><code>full_final_box_exact</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:18](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L18). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.full_final_box_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (H : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T)),
  TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase3.FullNativeSupport T F h H) (TurmiteLean.Phase3.fullFinalBox T F h H)
```

</details>

<details>
<summary><code>gamma_return_step_box_exact</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:30](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L30). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_step_box_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase3.ReturnStepSupport T F h γ I)
    (TurmiteLean.Phase3.returnStepBox T F h γ I)
```

</details>

<details>
<summary><code>gamma_return_box_exact</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:44](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L44). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase3.GammaReturnSupport T F h γ star O)
    (TurmiteLean.Phase3.gammaReturnBox T F h γ star O)
```

</details>

<details>
<summary><code>gamma_return_box_on_exact</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:50](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L50). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_on_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (xs : List (TurmiteLean.Phase3.GammaInterval T F h γ)),
  (∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ), I ∈ xs) →
    TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase3.GammaReturnSupport T F h γ star O)
      (TurmiteLean.Phase3.gammaReturnBoxOn T F h γ star O xs)
```

</details>

<details>
<summary><code>gamma_return_box_on</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:60](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L60). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_on : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (xs : List (TurmiteLean.Phase3.GammaInterval T F h γ)),
  (∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ), I ∈ xs) →
    TurmiteLean.Phase3.gammaReturnBox T F h γ star O = TurmiteLean.Phase3.gammaReturnBoxOn T F h γ star O xs
```

</details>

<details>
<summary><code>gamma_return_box_enumeration</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:64](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L64). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_enumeration : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (xs ys : List (TurmiteLean.Phase3.GammaInterval T F h γ)),
  (∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ), I ∈ xs) →
    (∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ), I ∈ ys) →
      TurmiteLean.Phase3.gammaReturnBoxOn T F h γ star O xs = TurmiteLean.Phase3.gammaReturnBoxOn T F h γ star O ys
```

</details>

<details>
<summary><code>gamma_return_box_on_membership</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:69](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L69). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_on_membership : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (xs ys : List (TurmiteLean.Phase3.GammaInterval T F h γ)),
  (∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ), I ∈ xs ↔ I ∈ ys) →
    TurmiteLean.Phase3.gammaReturnBoxOn T F h γ star O xs = TurmiteLean.Phase3.gammaReturnBoxOn T F h γ star O ys
```

</details>

<details>
<summary><code>gamma_return_box_on_repeat</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:77](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L77). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_on_repeat : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ) (xs : List (TurmiteLean.Phase3.GammaInterval T F h γ)),
  TurmiteLean.Phase3.gammaReturnBoxOn T F h γ star O (I :: I :: xs) =
    TurmiteLean.Phase3.gammaReturnBoxOn T F h γ star O (I :: xs)
```

</details>

<details>
<summary><code>gamma_return_box_representative</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:84](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L84). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_representative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I J : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.GammaReturnOrbit T F h γ star I J →
    TurmiteLean.Phase3.gammaReturnBox T F h γ star (TurmiteLean.Phase3.gammaReturnClass T F h γ star I) =
      TurmiteLean.Phase3.gammaReturnBox T F h γ star (TurmiteLean.Phase3.gammaReturnClass T F h γ star J)
```

</details>

<details>
<summary><code>gamma_return_box_nonempty</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:88](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L88). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_nonempty : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  TurmiteLean.Phase3.gammaReturnBox T F h γ star O ≠ TurmiteLean.BoundingBox.empty
```

</details>

<details>
<summary><code>gamma_return_box_full</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:95](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L95). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_full : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  TurmiteLean.Phase3.gammaReturnBox T F h γ star O =
    TurmiteLean.Phase3.fullFinalBox T F h (TurmiteLean.Phase3.gammaReturnToFinal T F h γ star O)
```

</details>

<details>
<summary><code>gamma_return_box_physical</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:103](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L103). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_physical : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  TurmiteLean.Phase3.gammaReturnBox T F h γ star O =
    TurmiteLean.BoundingBoxReconstruction.curveBox T F h
      ((TurmiteLean.Phase3.gammaReturnAffectedBijection T F h γ star).toFun O)
```

</details>

<details>
<summary><code>gamma_return_box_at_entry</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:112](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L112). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_at_entry : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnBox T F h γ star (TurmiteLean.Phase3.gammaReturnClass T F h γ star I) =
    TurmiteLean.BoundingBoxReconstruction.curveBox T F h
      (TurmiteLean.Reconstruction.newComponent T F (TurmiteLean.Phase2.intervalEnd T F h I.val).val)
```

</details>

<details>
<summary><code>final_successor_start_cell</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:120](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L120). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_successor_start_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.intervalStartCell T F h (TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J) =
    TurmiteLean.Phase3.intervalEndCell T F h J
```

</details>

<details>
<summary><code>final_predecessor_end_cell</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:126](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L126). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_predecessor_end_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.intervalEndCell T F h (TurmiteLean.Phase2.currentPredecessor T F h (F.switchConfiguration T) J) =
    TurmiteLean.Phase3.intervalStartCell T F h J
```

</details>

<details>
<summary><code>final_predecessor_native_class</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:132](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L132). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_predecessor_native_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T)
      (TurmiteLean.Phase2.currentPredecessor T F h (F.switchConfiguration T) J) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J
```

</details>

<details>
<summary><code>full_two_endpoint_box_exact</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:142](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L142). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.full_two_endpoint_box_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (H : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T))
  (xs : List (TurmiteLean.Phase2.Interval T F h)),
  (∀ (J : TurmiteLean.Phase2.Interval T F h), J ∈ xs) →
    TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase3.FullNativeSupport T F h H)
      (TurmiteLean.Phase3.fullTwoEndpointBoxOn T F h H xs)
```

</details>

<details>
<summary><code>gamma_return_box_two_endpoints</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:159](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L159). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_box_two_endpoints : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  TurmiteLean.Phase3.gammaReturnBox T F h γ star O =
    TurmiteLean.Phase3.fullTwoEndpointBoxOn T F h (TurmiteLean.Phase3.gammaReturnToFinal T F h γ star O)
      (TurmiteLean.Phase2.intervalLabels T F h)
```

</details>

<details>
<summary><code>GammaReturnBoxExamples.physical_box_certificate</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoxExamples.lean:13](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L13). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnBoxExamples.physical_box_certificate : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : F.Port) (n : Nat),
  0 < n →
    ∀ (b : TurmiteLean.BoundingBox.OptionalBox),
      (F.switchConfiguration T).curveGraph.power n (F.global p) = F.global p ∧
          (F.switchConfiguration T).curveGraph.power n (TurmiteLean.cross (F.global p)) =
            TurmiteLean.cross (F.global p) →
        TurmiteLean.BoundingBox.ofCells
              (TurmiteLean.BoundingBoxExamples.actualCells (F.switchConfiguration T) (F.global p) n) =
            b →
          TurmiteLean.BoundingBoxReconstruction.curveBox T F h (TurmiteLean.Reconstruction.newComponent T F p) = b
```

</details>

<details>
<summary><code>GammaReturnBoxExamples.blank_box</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoxExamples.lean:22](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L22). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnBoxExamples.blank_box : TurmiteLean.Phase3.gammaReturnBox
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
    (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) ⋯
    (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) ⋯
      TurmiteLean.Phase3.GammaReturnExamples.blankGammaInterval) =
  TurmiteLean.BoundingBoxExamples.joinedBox
```

</details>

<details>
<summary><code>GammaReturnBoxExamples.shared_boxes</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoxExamples.lean:27](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L27). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnBoxExamples.shared_boxes : ∀ (i : Fin 2),
  TurmiteLean.Phase3.gammaReturnBox TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
      TurmiteLean.Phase3.GammaStarExamples.single_shared_star
      (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
        TurmiteLean.Phase3.GammaStarExamples.single_shared_star
        (TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval i)) =
    if i = 0 then TurmiteLean.BoundingBoxExamples.northBox else TurmiteLean.BoundingBoxExamples.southBox
```

</details>

<details>
<summary><code>GammaReturnBoxExamples.adjacent_box</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoxExamples.lean:36](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L36). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
@TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box : ∀
  {adjacent_star0 :
    TurmiteLean.Phase3.Star TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)}
  (i : Fin 4) (hi : TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i = true),
  TurmiteLean.Phase3.gammaReturnBox TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) adjacent_star0
      (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) adjacent_star0
        (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi)) =
    TurmiteLean.BoundingBoxExamples.adjacentBox
```

</details>

<details>
<summary><code>GammaReturnBoxExamples.c1_physical_boxes</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoxExamples.lean:46](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L46). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnBoxExamples.c1_physical_boxes : ∀ (i : Fin 4),
  TurmiteLean.BoundingBoxReconstruction.curveBox TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      (TurmiteLean.Reconstruction.newComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry i).val) =
    TurmiteLean.Phase3.GammaReturnBoxExamples.c1Expected i
```

</details>

<details>
<summary><code>GammaReturnBoxExamples.c1_boxes</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoxExamples.lean:56](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L56). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnBoxExamples.c1_boxes : ∀ (i : Fin 4)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.c1GammaFlag i = true),
  TurmiteLean.Phase3.gammaReturnBox TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star
      (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star
        (TurmiteLean.Phase3.GammaReturnExamples.c1GammaInterval i hi)) =
    TurmiteLean.Phase3.GammaReturnBoxExamples.c1Expected i
```

</details>

<details>
<summary><code>GammaReturnBoxExamples.triple_physical_boxes</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoxExamples.lean:69](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L69). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnBoxExamples.triple_physical_boxes : ∀ (i : Fin 6),
  TurmiteLean.BoundingBoxReconstruction.curveBox TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      (TurmiteLean.Reconstruction.newComponent TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF (TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry i).val) =
    TurmiteLean.Phase3.GammaReturnBoxExamples.tripleExpected i
```

</details>

<details>
<summary><code>GammaReturnBoxExamples.triple_boxes</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoxExamples.lean:79](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L79). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnBoxExamples.triple_boxes : ∀ (i : Fin 6)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.tripleGammaFlag i = true),
  TurmiteLean.Phase3.gammaReturnBox TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma TurmiteLean.Phase3.GammaPhysicalExamples.triple_star
      (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma TurmiteLean.Phase3.GammaPhysicalExamples.triple_star
        (TurmiteLean.Phase3.GammaReturnExamples.tripleGammaInterval i hi)) =
    TurmiteLean.Phase3.GammaReturnBoxExamples.tripleExpected i
```

</details>

<details>
<summary><code>GammaReturnBoxExamples.two_piece_physical_boxes</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoxExamples.lean:87](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L87). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnBoxExamples.two_piece_physical_boxes : ∀ (i : Fin 6),
  TurmiteLean.BoundingBoxReconstruction.curveBox TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Reconstruction.newComponent TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF (TurmiteLean.Phase3.GammaPhysicalExamples.tripleEntry i).val) =
    TurmiteLean.Phase3.GammaReturnBoxExamples.twoPieceBox
```

</details>

<details>
<summary><code>GammaReturnBoxExamples.two_piece_boxes</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnBoxExamples.lean:97](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L97). D5b.5b S2. Supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6; MECHANISM lines 17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnBoxExamples.two_piece_boxes : ∀ (i : Fin 6)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.twoPieceGammaFlag i = true),
  TurmiteLean.Phase3.gammaReturnBox TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star
      (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star
        (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval i hi)) =
    TurmiteLean.Phase3.GammaReturnBoxExamples.twoPieceBox
```

</details>

<details>
<summary><code>GammaReturnExamples.return_from_finite_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:12](../TurmiteLean/Phase3/GammaReturnExamples.lean#L12). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.return_from_finite_table : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ) {n : Nat}
  (point : Fin n → TurmiteLean.Phase2.Interval T F h) (owned : Fin n → Bool)
  (owners : ∀ (i : Fin n), TurmiteLean.Phase3.ownerOld T F h (point i) = γ ↔ owned i = true) (next : Fin n → Fin n),
  (∀ (i : Fin n), TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) (point i) = point (next i)) →
    ∀ (i : Fin n) (hi : owned i = true),
      ((TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun ⟨point i, ⋯⟩).val =
        point (TurmiteLean.Phase3.GammaReturnExamples.returnIndex next owned i)
```

</details>

<details>
<summary><code>GammaReturnExamples.time_from_finite_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:35](../TurmiteLean/Phase3/GammaReturnExamples.lean#L35). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.time_from_finite_table : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) {n : Nat} (point : Fin n → TurmiteLean.Phase2.Interval T F h)
  (owned : Fin n → Bool) (owners : ∀ (i : Fin n), TurmiteLean.Phase3.ownerOld T F h (point i) = γ ↔ owned i = true)
  (next : Fin n → Fin n),
  (∀ (i : Fin n), TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) (point i) = point (next i)) →
    ∀ (i : Fin n) (hi : owned i = true),
      TurmiteLean.Phase3.gammaReturnTime T F h γ ⟨point i, ⋯⟩ = if owned (next i) = true then 1 else 2
```

</details>

<details>
<summary><code>GammaReturnExamples.inverse_from_forward_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:47](../TurmiteLean/Phase3/GammaReturnExamples.lean#L47). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.inverse_from_forward_table : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (I J : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun I = J →
    (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).invFun J = I
```

</details>

<details>
<summary><code>GammaReturnExamples.single_blank_owners</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:56](../TurmiteLean/Phase3/GammaReturnExamples.lean#L56). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.single_blank_owners : ∀ (i : Fin 2),
  TurmiteLean.Phase3.ownerOld TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
      TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0 ↔
    TurmiteLean.Phase3.GammaReturnExamples.singleGammaFlag i = true
```

</details>

<details>
<summary><code>GammaReturnExamples.blank_return_two_steps</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:70](../TurmiteLean/Phase3/GammaReturnExamples.lean#L70). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.blank_return_two_steps : (TurmiteLean.Phase3.gammaReturnPermutation
          TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
          (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) ⋯).toFun
      TurmiteLean.Phase3.GammaReturnExamples.blankGammaInterval =
    TurmiteLean.Phase3.GammaReturnExamples.blankGammaInterval ∧
  TurmiteLean.Phase3.gammaReturnTime TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0)
      TurmiteLean.Phase3.GammaReturnExamples.blankGammaInterval =
    2
```

</details>

<details>
<summary><code>GammaReturnExamples.blank_backward_two_steps</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:78](../TurmiteLean/Phase3/GammaReturnExamples.lean#L78). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.blank_backward_two_steps : (TurmiteLean.Phase3.gammaReturnPermutation
        TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) ⋯).invFun
    TurmiteLean.Phase3.GammaReturnExamples.blankGammaInterval =
  TurmiteLean.Phase3.GammaReturnExamples.blankGammaInterval
```

</details>

<details>
<summary><code>GammaReturnExamples.shared_return_one_step</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:82](../TurmiteLean/Phase3/GammaReturnExamples.lean#L82). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.shared_return_one_step : ∀ (i : Fin 2),
  (TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
            TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
            TurmiteLean.Phase3.GammaStarExamples.single_shared_star).toFun
        (TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval i) =
      TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval i ∧
    TurmiteLean.Phase3.gammaReturnTime TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
        (TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval i) =
      1
```

</details>

<details>
<summary><code>GammaReturnExamples.adjacent_owners</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:96](../TurmiteLean/Phase3/GammaReturnExamples.lean#L96). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.adjacent_owners : ∀ (i : Fin 4),
  TurmiteLean.Phase3.ownerOld TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase2.SwitchExamples.adjInterval i) =
      TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0 ↔
    TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i = true
```

</details>

<details>
<summary><code>GammaReturnExamples.adjacent_return_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:113](../TurmiteLean/Phase3/GammaReturnExamples.lean#L113). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.adjacent_return_table : ∀ (i : Fin 4)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i = true),
  ((TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
            ⋯ (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
            TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive).toFun
        (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi)).val =
    TurmiteLean.Phase2.SwitchExamples.adjInterval (TurmiteLean.Phase2.SwitchExamples.piNone i)
```

</details>

<details>
<summary><code>GammaReturnExamples.adjacent_return_times</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:119](../TurmiteLean/Phase3/GammaReturnExamples.lean#L119). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.adjacent_return_times : ∀ (i : Fin 4)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i = true),
  TurmiteLean.Phase3.gammaReturnTime TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
      (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi) =
    2
```

</details>

<details>
<summary><code>GammaReturnExamples.c1_owners</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:125](../TurmiteLean/Phase3/GammaReturnExamples.lean#L125). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.c1_owners : ∀ (i : Fin 4),
  TurmiteLean.Phase3.ownerOld TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma ↔
    TurmiteLean.Phase3.GammaReturnExamples.c1GammaFlag i = true
```

</details>

<details>
<summary><code>GammaReturnExamples.c1_full_successor</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:129](../TurmiteLean/Phase3/GammaReturnExamples.lean#L129). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.c1_full_successor : ∀ (i : Fin 4),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.switchConfiguration
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Old)
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval (TurmiteLean.Phase3.InteractionBlocksExamples.c1FinalNext i)
```

</details>

<details>
<summary><code>GammaReturnExamples.c1_return_fixed</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:133](../TurmiteLean/Phase3/GammaReturnExamples.lean#L133). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.c1_return_fixed : ∀ (i : Fin 4)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.c1GammaFlag i = true),
  (TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star).toFun
      (TurmiteLean.Phase3.GammaReturnExamples.c1GammaInterval i hi) =
    TurmiteLean.Phase3.GammaReturnExamples.c1GammaInterval i hi
```

</details>

<details>
<summary><code>GammaReturnExamples.c1_return_times</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:140](../TurmiteLean/Phase3/GammaReturnExamples.lean#L140). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.c1_return_times : ∀ (i : Fin 4)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.c1GammaFlag i = true),
  TurmiteLean.Phase3.gammaReturnTime TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma (TurmiteLean.Phase3.GammaReturnExamples.c1GammaInterval i hi) =
    2
```

</details>

<details>
<summary><code>GammaReturnExamples.triple_owners</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:145](../TurmiteLean/Phase3/GammaReturnExamples.lean#L145). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.triple_owners : ∀ (i : Fin 6),
  TurmiteLean.Phase3.ownerOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
          TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates i) =
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma ↔
    TurmiteLean.Phase3.GammaReturnExamples.tripleGammaFlag i = true
```

</details>

<details>
<summary><code>GammaReturnExamples.triple_return_fixed</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:150](../TurmiteLean/Phase3/GammaReturnExamples.lean#L150). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.triple_return_fixed : ∀ (i : Fin 6)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.tripleGammaFlag i = true),
  (TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma
          TurmiteLean.Phase3.GammaPhysicalExamples.triple_star).toFun
      (TurmiteLean.Phase3.GammaReturnExamples.tripleGammaInterval i hi) =
    TurmiteLean.Phase3.GammaReturnExamples.tripleGammaInterval i hi
```

</details>

<details>
<summary><code>GammaReturnExamples.triple_return_times</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:157](../TurmiteLean/Phase3/GammaReturnExamples.lean#L157). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.triple_return_times : ∀ (i : Fin 6)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.tripleGammaFlag i = true),
  TurmiteLean.Phase3.gammaReturnTime TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma
      (TurmiteLean.Phase3.GammaReturnExamples.tripleGammaInterval i hi) =
    2
```

</details>

<details>
<summary><code>GammaReturnExamples.two_piece_full_final_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:164](../TurmiteLean/Phase3/GammaReturnExamples.lean#L164). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.two_piece_full_final_table : ∀ (i : Fin 6),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.switchConfiguration
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld)
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates i) =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Phase3.GammaReturnExamples.twoPieceFinalNext i)
```

</details>

<details>
<summary><code>GammaReturnExamples.two_piece_owners</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:169](../TurmiteLean/Phase3/GammaReturnExamples.lean#L169). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.two_piece_owners : ∀ (i : Fin 6),
  TurmiteLean.Phase3.ownerOld TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates i) =
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma ↔
    TurmiteLean.Phase3.GammaReturnExamples.twoPieceGammaFlag i = true
```

</details>

<details>
<summary><code>GammaReturnExamples.two_piece_return_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:175](../TurmiteLean/Phase3/GammaReturnExamples.lean#L175). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.two_piece_return_table : ∀ (i : Fin 6)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.twoPieceGammaFlag i = true),
  ((TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
            TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
            TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
            TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
            TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star).toFun
        (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval i hi)).val =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Phase3.GammaReturnExamples.twoPieceReturnNext i)
```

</details>

<details>
<summary><code>GammaReturnExamples.two_piece_return_times</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:181](../TurmiteLean/Phase3/GammaReturnExamples.lean#L181). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.two_piece_return_times : ∀ (i : Fin 6)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.twoPieceGammaFlag i = true),
  TurmiteLean.Phase3.gammaReturnTime TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
      (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval i hi) =
    if i = 0 ∨ i = 1 then 1 else 2
```

</details>

<details>
<summary><code>GammaReturnExamples.shared_backward_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:187](../TurmiteLean/Phase3/GammaReturnExamples.lean#L187). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.shared_backward_table : ∀ (i : Fin 2),
  (TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
          TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
          TurmiteLean.Phase3.GammaStarExamples.single_shared_star).invFun
      (TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval i) =
    TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval i
```

</details>

<details>
<summary><code>GammaReturnExamples.c1_backward_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:191](../TurmiteLean/Phase3/GammaReturnExamples.lean#L191). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.c1_backward_table : ∀ (i : Fin 4)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.c1GammaFlag i = true),
  (TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star).invFun
      (TurmiteLean.Phase3.GammaReturnExamples.c1GammaInterval i hi) =
    TurmiteLean.Phase3.GammaReturnExamples.c1GammaInterval i hi
```

</details>

<details>
<summary><code>GammaReturnExamples.triple_backward_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:195](../TurmiteLean/Phase3/GammaReturnExamples.lean#L195). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.triple_backward_table : ∀ (i : Fin 6)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.tripleGammaFlag i = true),
  (TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma
          TurmiteLean.Phase3.GammaPhysicalExamples.triple_star).invFun
      (TurmiteLean.Phase3.GammaReturnExamples.tripleGammaInterval i hi) =
    TurmiteLean.Phase3.GammaReturnExamples.tripleGammaInterval i hi
```

</details>

<details>
<summary><code>GammaReturnExamples.adjacent_backward_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:199](../TurmiteLean/Phase3/GammaReturnExamples.lean#L199). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.adjacent_backward_table : ∀ (i : Fin 4)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i = true),
  ((TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
            ⋯ (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
            TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive).invFun
        (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi)).val =
    TurmiteLean.Phase2.SwitchExamples.adjInterval (TurmiteLean.Phase2.SwitchExamples.piNone i)
```

</details>

<details>
<summary><code>GammaReturnExamples.two_piece_backward_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnExamples.lean:209](../TurmiteLean/Phase3/GammaReturnExamples.lean#L209). D5b.4c-b R2. Supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnExamples.two_piece_backward_table : ∀ (i : Fin 6)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.twoPieceGammaFlag i = true),
  ((TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
            TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
            TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
            TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
            TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star).invFun
        (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval i hi)).val =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      (TurmiteLean.Phase3.GammaReturnExamples.twoPieceReturnPrev i)
```

</details>

<details>
<summary><code>single_factor_off_self</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisation.lean:10](../TurmiteLean/Phase3/GammaReturnFactorisation.lean#L10). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_factor_off_self : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.SelfPredicate T F h γ (TurmiteLean.Phase2.intervalEnd T F h J).val.cell →
    TurmiteLean.Phase2.intervalEndSwitch T F h x.val J = J
```

</details>

<details>
<summary><code>single_product_off_self</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisation.lean:20](../TurmiteLean/Phase3/GammaReturnFactorisation.lean#L20). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_product_off_self : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (xs : List F.CellIn),
  (∀ (x : F.CellIn), x ∈ xs → TurmiteLean.Phase3.SinglePredicate T F h γ x) →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.SelfPredicate T F h γ (TurmiteLean.Phase2.intervalEnd T F h J).val.cell →
        TurmiteLean.Phase2.endSwitchProduct T F h (List.map Subtype.val xs) J = J
```

</details>

<details>
<summary><code>final_successor_off_slots</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisation.lean:33](../TurmiteLean/Phase3/GammaReturnFactorisation.lean#L33). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_successor_off_slots : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ),
      (¬∃ x, TurmiteLean.Phase3.gammaIncoming T F h γ x = I) →
        TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) I.val =
          ((TurmiteLean.Phase3.gammaRestriction T F h γ).toFun I).val
```

</details>

<details>
<summary><code>gamma_return_off_slots</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisation.lean:43](../TurmiteLean/Phase3/GammaReturnFactorisation.lean#L43). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_off_slots : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (¬∃ x, TurmiteLean.Phase3.gammaIncoming T F h γ x = I) →
    (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun I =
      (TurmiteLean.Phase3.gammaRestriction T F h γ).toFun I
```

</details>

<details>
<summary><code>gamma_return_at_slot</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisation.lean:48](../TurmiteLean/Phase3/GammaReturnFactorisation.lean#L48). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_at_slot : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
  (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun (TurmiteLean.Phase3.gammaIncoming T F h γ x.val) =
    (TurmiteLean.Phase3.gammaRestriction T F h γ).toFun
      (TurmiteLean.Phase3.gammaIncoming T F h γ ((TurmiteLean.Phase3.companionSiteRotation T F h γ star K).toFun x).val)
```

</details>

<details>
<summary><code>gamma_return_factorisation_pointwise</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisation.lean:57](../TurmiteLean/Phase3/GammaReturnFactorisation.lean#L57). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_factorisation_pointwise : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun I =
    (TurmiteLean.Phase3.gammaRestriction T F h γ).toFun ((TurmiteLean.Phase3.companionSlotProduct T F h γ star).toFun I)
```

</details>

<details>
<summary><code>gamma_return_inverse_factorisation</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisation.lean:70](../TurmiteLean/Phase3/GammaReturnFactorisation.lean#L70). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_inverse_factorisation : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).invFun I =
    (TurmiteLean.Phase3.companionSlotProduct T F h γ star).invFun
      ((TurmiteLean.Phase3.gammaRestriction T F h γ).invFun I)
```

</details>

<details>
<summary><code>gamma_return_factorisation</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisation.lean:78](../TurmiteLean/Phase3/GammaReturnFactorisation.lean#L78). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_factorisation : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ),
  TurmiteLean.Phase3.gammaReturnPermutation T F h γ star =
    (TurmiteLean.Phase3.companionSlotProduct T F h γ star).trans (TurmiteLean.Phase3.gammaRestriction T F h γ)
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.control_add</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:15](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L15). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
@TurmiteLean.Phase3.GammaReturnFactorisationExamples.control_add : ∀ {A : Type} (f : A → A) (m n : Nat) (x : A),
  TurmiteLean.Phase3.GammaReturnFactorisationExamples.controlPower f (m + n) x =
    TurmiteLean.Phase3.GammaReturnFactorisationExamples.controlPower f m
      (TurmiteLean.Phase3.GammaReturnFactorisationExamples.controlPower f n x)
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.control_fixed</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:30](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L30). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
@TurmiteLean.Phase3.GammaReturnFactorisationExamples.control_fixed : ∀ {A : Type} (f : A → A),
  (∀ (x : A), f x = x) → ∀ (x y : A), TurmiteLean.Phase3.GammaReturnFactorisationExamples.ControlOrbit f x y ↔ x = y
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.triple_slot_value</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:40](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L40). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.triple_slot_value : ∀ (i : Fin 3),
  (TurmiteLean.Phase3.GammaReturnFactorisationExamples.tripleSlot i).val =
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleGammaLabel i)
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.triple_slot_cover</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:45](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L45). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.triple_slot_cover : ∀
  (I :
    TurmiteLean.Phase3.GammaInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma),
  ∃ i, TurmiteLean.Phase3.GammaReturnFactorisationExamples.tripleSlot i = I
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.triple_slot_injective</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:53](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L53). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
@TurmiteLean.Phase3.GammaReturnFactorisationExamples.triple_slot_injective : ∀ {i j : Fin 3},
  TurmiteLean.Phase3.GammaReturnFactorisationExamples.tripleSlot i =
      TurmiteLean.Phase3.GammaReturnFactorisationExamples.tripleSlot j →
    i = j
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.triple_physical_fixed</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:61](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L61). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.triple_physical_fixed : ∀
  (I :
    TurmiteLean.Phase3.GammaInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma),
  (TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma
          TurmiteLean.Phase3.GammaPhysicalExamples.triple_star).toFun
      I =
    I
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.triple_delta_slot</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:76](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L76). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.triple_delta_slot : ∀ (i : Fin 3),
  (TurmiteLean.Phase3.gammaRestriction TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma).toFun
      (TurmiteLean.Phase3.GammaReturnFactorisationExamples.tripleSlot i) =
    TurmiteLean.Phase3.GammaReturnFactorisationExamples.tripleSlot
      (TurmiteLean.Phase3.GammaReturnFactorisationExamples.triplePrevSite i)
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.triple_wrong_direction_table</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:85](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L85). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.triple_wrong_direction_table : ∀ (i : Fin 3),
  TurmiteLean.Phase3.GammaReturnFactorisationExamples.tripleWrongDirection.toFun
      (TurmiteLean.Phase3.GammaReturnFactorisationExamples.tripleSlot i) =
    TurmiteLean.Phase3.GammaReturnFactorisationExamples.tripleSlot
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleNextSite i)
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.triple_correct_control_count</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:95](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L95). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.triple_correct_control_count : TurmiteLean.HasCardinality
  (Quotient
    (TurmiteLean.Phase3.GammaReturnFactorisationExamples.controlSetoid
      (TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma
          TurmiteLean.Phase3.GammaPhysicalExamples.triple_star).toFun))
  3
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.triple_wrong_control_count</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:104](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L104). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.triple_wrong_control_count : TurmiteLean.HasCardinality
  (Quotient
    (TurmiteLean.Phase3.GammaReturnFactorisationExamples.controlSetoid
      TurmiteLean.Phase3.GammaReturnFactorisationExamples.tripleWrongDirection.toFun))
  1
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.two_piece_off_zero</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:122](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L122). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.two_piece_off_zero : ¬∃ x,
    TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma x =
      TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 0 ⋯
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.two_piece_theta_zero</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:131](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L131). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.two_piece_theta_zero : TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPieceTheta.toFun
    (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 0 ⋯) =
  TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 0 ⋯
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.two_piece_theta_three</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:134](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L134). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.two_piece_theta_three : TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPieceTheta.toFun
    (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 3 ⋯) =
  TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 4 ⋯
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.two_piece_delta_zero</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:141](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L141). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.two_piece_delta_zero : TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPieceDelta.toFun
    (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 0 ⋯) =
  TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 3 ⋯
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.two_piece_wrong_order</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:147](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L147). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.two_piece_wrong_order : (TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPieceDelta.trans
          TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPieceTheta).toFun
      (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 0 ⋯) =
    TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 4 ⋯ ∧
  TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPiecePsi.toFun
        (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 0 ⋯) =
      TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 3 ⋯ ∧
    TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 4 ⋯ ≠
      TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 3 ⋯
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.two_piece_same_piece</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:159](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L159). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.two_piece_same_piece : TurmiteLean.Phase3.pieceOf
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
    TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
    (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 0 ⋯) =
  TurmiteLean.Phase3.pieceOf TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 3 ⋯)
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.two_piece_not_descending</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:165](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L165). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.two_piece_not_descending : TurmiteLean.Phase3.pieceOf
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
      TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
      (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 0 ⋯) =
    TurmiteLean.Phase3.pieceOf TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
      (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 3 ⋯) ∧
  TurmiteLean.Phase3.pieceOf TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
        (TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPieceTheta.toFun
          (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 0 ⋯)) ≠
      TurmiteLean.Phase3.pieceOf TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
        (TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPieceTheta.toFun
          (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 3 ⋯)) ∧
    TurmiteLean.Phase3.pieceOf TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
        (TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPiecePsi.toFun
          (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 0 ⋯)) ≠
      TurmiteLean.Phase3.pieceOf TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
        (TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPiecePsi.toFun
          (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval 3 ⋯))
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.control_conjugacy</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:180](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L180). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
@TurmiteLean.Phase3.GammaReturnFactorisationExamples.control_conjugacy : ∀ {A B : Type} (f : A → A) (g : B → B)
  (e : TurmiteLean.Bijection A B),
  (∀ (x : A), e.toFun (f x) = g (e.toFun x)) →
    ∀ (x y : A),
      TurmiteLean.Phase3.GammaReturnFactorisationExamples.ControlOrbit f x y ↔
        TurmiteLean.Phase3.GammaReturnFactorisationExamples.ControlOrbit g (e.toFun x) (e.toFun y)
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.two_piece_gamma_cover</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:193](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L193). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.two_piece_gamma_cover : ∀
  (I :
    TurmiteLean.Phase3.GammaInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma),
  ∃ i hi, TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval i hi = I
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.two_piece_control_related</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:200](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L200). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.two_piece_control_related : ∀
  (I J :
    TurmiteLean.Phase3.GammaInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma),
  TurmiteLean.Phase3.GammaReturnFactorisationExamples.ControlOrbit
    TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPiecePsi.toFun I J
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.control_one_count</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:223](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L223). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
@TurmiteLean.Phase3.GammaReturnFactorisationExamples.control_one_count : ∀ {A : Type} (f : A → A) (base : A),
  (∀ (x y : A), TurmiteLean.Phase3.GammaReturnFactorisationExamples.ControlOrbit f x y) →
    TurmiteLean.HasCardinality (Quotient (TurmiteLean.Phase3.GammaReturnFactorisationExamples.controlSetoid f)) 1
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.two_piece_correct_and_wrong_counts</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:228](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L228). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.two_piece_correct_and_wrong_counts : TurmiteLean.HasCardinality
    (Quotient
      (TurmiteLean.Phase3.GammaReturnFactorisationExamples.controlSetoid
        TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPiecePsi.toFun))
    1 ∧
  TurmiteLean.HasCardinality
    (Quotient
      (TurmiteLean.Phase3.GammaReturnFactorisationExamples.controlSetoid
        (TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPieceDelta.trans
            TurmiteLean.Phase3.GammaReturnFactorisationExamples.twoPieceTheta).toFun))
    1
```

</details>

<details>
<summary><code>GammaReturnFactorisationExamples.adjacent_ids_retained</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean:238](../TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean#L238). D5b.4c-b R3. Supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnFactorisationExamples.adjacent_ids_retained : TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionX ≠
    TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionY ∧
  ∀
    (I :
      TurmiteLean.Phase3.GammaInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)),
    TurmiteLean.Phase3.CompanionSlotPredicate TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
        ⋯ (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionX
        I →
      ¬TurmiteLean.Phase3.CompanionSlotPredicate TurmiteLean.GeometricExamples.blank
          TurmiteLean.GeometricExamples.adjacent ⋯ (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
          TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionY I
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.native_control_power</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:11](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L11). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.native_control_power : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ) (n : Nat)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnPower T F h γ star n I =
    TurmiteLean.Phase3.GammaReturnFactorisationExamples.controlPower
      (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun n I
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.native_control_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:17](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L17). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.native_control_iff : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (I J : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.GammaReturnOrbit T F h γ star I J ↔
    TurmiteLean.Phase3.GammaReturnFactorisationExamples.ControlOrbit
      (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun I J
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.count_from_control</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:29](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L29). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.count_from_control : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ) {n : Nat},
  TurmiteLean.HasCardinality
      (Quotient
        (TurmiteLean.Phase3.GammaReturnFactorisationExamples.controlSetoid
          (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun))
      n →
    TurmiteLean.HasCardinality (TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star) n
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.blank_gamma_unique</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:35](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L35). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.blank_gamma_unique : ∀
  (I :
    TurmiteLean.Phase3.GammaInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0)),
  I = TurmiteLean.Phase3.GammaReturnExamples.blankGammaInterval
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.blank_native_count</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:41](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L41). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.blank_native_count : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.GammaReturnOrbitClass TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
    (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) ⋯)
  1
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.shared_physical_fixed</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:48](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L48). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.shared_physical_fixed : ∀
  (I :
    TurmiteLean.Phase3.GammaInterval TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma),
  (TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
          TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
          TurmiteLean.Phase3.GammaStarExamples.single_shared_star).toFun
      I =
    I
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.shared_native_count</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:55](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L55). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.shared_native_count : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.GammaReturnOrbitClass TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
    TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
    TurmiteLean.Phase3.GammaStarExamples.single_shared_star)
  2
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.adjacent_gamma_cover</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:70](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L70). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.adjacent_gamma_cover : ∀
  (I :
    TurmiteLean.Phase3.GammaInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)),
  ∃ i hi, TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi = I
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.adjacent_native_count</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:76](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L76). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.adjacent_native_count : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.GammaReturnOrbitClass TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive)
  1
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.c1_native_count</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:90](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L90). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.c1_native_count : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.GammaReturnOrbitClass TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
    TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
    TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star)
  2
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.triple_native_count</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:94](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L94). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.triple_native_count : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.GammaReturnOrbitClass TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma TurmiteLean.Phase3.GammaPhysicalExamples.triple_star)
  3
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.two_piece_native_count</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:97](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L97). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.two_piece_native_count : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.GammaReturnOrbitClass TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star)
  1
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.two_piece_full_final_count</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:103](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L103). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.two_piece_full_final_count : TurmiteLean.HasCardinality
  (TurmiteLean.Phase2.CurrentIntervalOrbitClass TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
    TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.switchConfiguration
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld))
  1
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.two_piece_actual_curve_count</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:108](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L108). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.two_piece_actual_curve_count : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.AffectedComponents
    (TurmiteLean.Phase3.GammaPhysicalExamples.tripleF.switchConfiguration
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld))
  1
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.c1_compressed_to_piece_not_injective</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:112](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L112). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.c1_compressed_to_piece_not_injective : ∃ O P,
  O ≠ P ∧
    TurmiteLean.Phase3.gammaReturnToPieceComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star O =
      TurmiteLean.Phase3.gammaReturnToPieceComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star P
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.c1_two_compressed_orbits_one_component</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:123](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L123). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.c1_two_compressed_orbits_one_component : TurmiteLean.HasCardinality
    (TurmiteLean.Phase3.GammaReturnOrbitClass TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star)
    2 ∧
  TurmiteLean.HasCardinality
    (TurmiteLean.Phase3.PieceComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma)
    1
```

</details>

<details>
<summary><code>GammaReturnOrbitExamples.adjacent_empty_interval_retained</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbitExamples.lean:128](../TurmiteLean/Phase3/GammaReturnOrbitExamples.lean#L128). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnOrbitExamples.adjacent_empty_interval_retained : TurmiteLean.SegmentExtraction.FirstReturn
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
    (TurmiteLean.Phase2.SwitchExamples.adjEntry 3).val TurmiteLean.GeometricExamples.adjacentEast 0 ∧
  TurmiteLean.Phase3.gammaReturnTime TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
      (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval 3 ⋯) =
    2
```

</details>

<details>
<summary><code>gamma_return_power_zero</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:16](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L16). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_power_zero : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnPower T F h γ star 0 I = I
```

</details>

<details>
<summary><code>gamma_return_power_succ</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:18](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L18). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_power_succ : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (n : Nat) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnPower T F h γ star (n + 1) I =
    (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun
      (TurmiteLean.Phase3.gammaReturnPower T F h γ star n I)
```

</details>

<details>
<summary><code>gamma_return_power_add</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:21](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L21). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_power_add : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (m n : Nat) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnPower T F h γ star (m + n) I =
    TurmiteLean.Phase3.gammaReturnPower T F h γ star m (TurmiteLean.Phase3.gammaReturnPower T F h γ star n I)
```

</details>

<details>
<summary><code>gamma_return_orbit_refl</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:30](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L30). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_orbit_refl : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.GammaReturnOrbit T F h γ star I I
```

</details>

<details>
<summary><code>gamma_return_orbit_symm</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:32](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L32). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_orbit_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) {I J : TurmiteLean.Phase3.GammaInterval T F h γ},
  TurmiteLean.Phase3.GammaReturnOrbit T F h γ star I J → TurmiteLean.Phase3.GammaReturnOrbit T F h γ star J I
```

</details>

<details>
<summary><code>gamma_return_orbit_trans</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:37](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L37). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_orbit_trans : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) {I J K : TurmiteLean.Phase3.GammaInterval T F h γ},
  TurmiteLean.Phase3.GammaReturnOrbit T F h γ star I J →
    TurmiteLean.Phase3.GammaReturnOrbit T F h γ star J K → TurmiteLean.Phase3.GammaReturnOrbit T F h γ star I K
```

</details>

<details>
<summary><code>gamma_return_class_eq_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:54](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L54). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_class_eq_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I J : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnClass T F h γ star I = TurmiteLean.Phase3.gammaReturnClass T F h γ star J ↔
    TurmiteLean.Phase3.GammaReturnOrbit T F h γ star I J
```

</details>

<details>
<summary><code>gamma_return_elapsed_bounds</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:63](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L63). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_elapsed_bounds : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (n : Nat) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  n ≤ TurmiteLean.Phase3.gammaReturnElapsed T F h γ star n I ∧
    TurmiteLean.Phase3.gammaReturnElapsed T F h γ star n I ≤ 2 * n
```

</details>

<details>
<summary><code>gamma_return_power_expansion</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:72](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L72). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_power_expansion : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (n : Nat) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.gammaReturnPower T F h γ star n I).val =
    TurmiteLean.Phase2.currentIntervalPower T F h (F.switchConfiguration T)
      (TurmiteLean.Phase3.gammaReturnElapsed T F h γ star n I) I.val
```

</details>

<details>
<summary><code>gamma_normalize_gamma</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:90](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L90). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_normalize_gamma : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (J : TurmiteLean.Phase2.Interval T F h)
  (hit : TurmiteLean.Phase3.ownerOld T F h J = γ), TurmiteLean.Phase3.gammaNormalize T F h γ star J = ⟨J, hit⟩
```

</details>

<details>
<summary><code>gamma_normalize_non_gamma</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:95](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L95). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_normalize_non_gamma : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h J ≠ γ →
    (TurmiteLean.Phase3.gammaNormalize T F h γ star J).val =
      TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J
```

</details>

<details>
<summary><code>gamma_normalize_entry</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:100](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L100). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_normalize_entry : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaNormalize T F h γ star I.val = I
```

</details>

<details>
<summary><code>gamma_normalize_step</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:103](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L103). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_normalize_step : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.gammaNormalize T F h γ star
      (TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J) =
    if TurmiteLean.Phase3.ownerOld T F h J = γ then
      (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun (TurmiteLean.Phase3.gammaNormalize T F h γ star J)
    else TurmiteLean.Phase3.gammaNormalize T F h γ star J
```

</details>

<details>
<summary><code>gamma_full_power_contraction</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:120](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L120). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_full_power_contraction : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (n : Nat) (J : TurmiteLean.Phase2.Interval T F h),
  ∃ m,
    m ≤ n ∧
      TurmiteLean.Phase3.gammaReturnPower T F h γ star m (TurmiteLean.Phase3.gammaNormalize T F h γ star J) =
        TurmiteLean.Phase3.gammaNormalize T F h γ star
          (TurmiteLean.Phase2.currentIntervalPower T F h (F.switchConfiguration T) n J)
```

</details>

<details>
<summary><code>gamma_normalize_respects_final</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:134](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L134). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_normalize_respects_final : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) {J K : TurmiteLean.Phase2.Interval T F h},
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h (F.switchConfiguration T) J K →
    TurmiteLean.Phase3.GammaReturnOrbit T F h γ star (TurmiteLean.Phase3.gammaNormalize T F h γ star J)
      (TurmiteLean.Phase3.gammaNormalize T F h γ star K)
```

</details>

<details>
<summary><code>gamma_return_native_iff_final</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:142](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L142). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_native_iff_final : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I J : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.GammaReturnOrbit T F h γ star I J ↔
    TurmiteLean.Phase2.CurrentIntervalOrbit T F h (F.switchConfiguration T) I.val J.val
```

</details>

<details>
<summary><code>gamma_return_to_final_class</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:163](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L163). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_to_final_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnToFinal T F h γ star (TurmiteLean.Phase3.gammaReturnClass T F h γ star I) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) I.val
```

</details>

<details>
<summary><code>final_to_gamma_return_class</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:167](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L167). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_to_gamma_return_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.finalToGammaReturn T F h γ star
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J) =
    TurmiteLean.Phase3.gammaReturnClass T F h γ star (TurmiteLean.Phase3.gammaNormalize T F h γ star J)
```

</details>

<details>
<summary><code>gamma_return_quotient_left_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:171](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L171). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_quotient_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  TurmiteLean.Phase3.finalToGammaReturn T F h γ star (TurmiteLean.Phase3.gammaReturnToFinal T F h γ star O) = O
```

</details>

<details>
<summary><code>gamma_return_quotient_right_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:176](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L176). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_quotient_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ)
  (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T)),
  TurmiteLean.Phase3.gammaReturnToFinal T F h γ star (TurmiteLean.Phase3.finalToGammaReturn T F h γ star O) = O
```

</details>

<details>
<summary><code>gamma_return_affected_representative</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:199](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L199). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_affected_representative : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  ((TurmiteLean.Phase3.gammaReturnAffectedBijection T F h γ star).toFun
        (TurmiteLean.Phase3.gammaReturnClass T F h γ star I)).val =
    (F.switchConfiguration T).curveComponent (F.global (TurmiteLean.Phase2.intervalEnd T F h I.val).val)
```

</details>

<details>
<summary><code>gamma_return_block_forward</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:206](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L206). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_block_forward : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnBlock T F h γ star ((TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun I) =
    TurmiteLean.Phase3.gammaReturnBlock T F h γ star I
```

</details>

<details>
<summary><code>gamma_return_block_backward</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:212](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L212). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_block_backward : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnBlock T F h γ star ((TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).invFun I) =
    TurmiteLean.Phase3.gammaReturnBlock T F h γ star I
```

</details>

<details>
<summary><code>gamma_return_block_native</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:218](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L218). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_block_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) {I J : TurmiteLean.Phase3.GammaInterval T F h γ},
  TurmiteLean.Phase3.GammaReturnOrbit T F h γ star I J →
    TurmiteLean.Phase3.gammaReturnBlock T F h γ star I = TurmiteLean.Phase3.gammaReturnBlock T F h γ star J
```

</details>

<details>
<summary><code>gamma_return_piece_class</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:225](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L225). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_piece_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnToPieceComponent T F h γ star (TurmiteLean.Phase3.gammaReturnClass T F h γ star I) =
    TurmiteLean.Phase3.gammaReturnBlock T F h γ star I
```

</details>

<details>
<summary><code>gamma_return_piece_commutes</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:228](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L228). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_piece_commutes : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  TurmiteLean.Phase3.gammaReturnToPieceComponent T F h γ star O =
    TurmiteLean.Phase3.finalToPieceComponent T F h γ star
      ((TurmiteLean.Phase3.gammaReturnOrbitBijection T F h γ star).toFun O)
```

</details>

<details>
<summary><code>gamma_return_piece_surjective</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnOrbits.lean:232](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L232). D5b.4c-b R4. Supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7; MECHANISM lines 17851–17864,17880–17917,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ,STAR; independently defined native Ψ relation. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_piece_surjective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ),
  ∃ O, TurmiteLean.Phase3.gammaReturnToPieceComponent T F h γ star O = C
```

</details>

<details>
<summary><code>return_labels_mem</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:50](../TurmiteLean/Phase3/GammaReturnSupport.lean#L50). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.return_labels_mem : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ) (J : TurmiteLean.Phase2.Interval T F h),
  J ∈ TurmiteLean.Phase3.returnLabels T F h γ I ↔ ∃ k, TurmiteLean.Phase3.returnStepInterval T F h γ I k = J
```

</details>

<details>
<summary><code>return_labels_one</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:55](../TurmiteLean/Phase3/GammaReturnSupport.lean#L55). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.return_labels_one : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnTime T F h γ I = 1 → TurmiteLean.Phase3.returnLabels T F h γ I = [I.val]
```

</details>

<details>
<summary><code>return_labels_two</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:58](../TurmiteLean/Phase3/GammaReturnSupport.lean#L58). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.return_labels_two : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnTime T F h γ I = 2 →
    TurmiteLean.Phase3.returnLabels T F h γ I =
      [I.val, TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) I.val]
```

</details>

<details>
<summary><code>gamma_return_step_cases</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:62](../TurmiteLean/Phase3/GammaReturnSupport.lean#L62). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_step_cases : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.gammaReturnTime T F h γ I = 1 ∧ TurmiteLean.Phase3.returnLabels T F h γ I = [I.val] ∨
    TurmiteLean.Phase3.gammaReturnTime T F h γ I = 2 ∧
      TurmiteLean.Phase3.returnLabels T F h γ I =
        [I.val, TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) I.val]
```

</details>

<details>
<summary><code>return_step_support_labels</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:70](../TurmiteLean/Phase3/GammaReturnSupport.lean#L70). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.return_step_support_labels : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ) (c : TurmiteLean.Cell),
  TurmiteLean.Phase3.ReturnStepSupport T F h γ I c ↔
    ∃ J, J ∈ TurmiteLean.Phase3.returnLabels T F h γ I ∧ TurmiteLean.Phase3.IntervalCellContribution T F h J c
```

</details>

<details>
<summary><code>gamma_return_step_arc_cells</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:80](../TurmiteLean/Phase3/GammaReturnSupport.lean#L80). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_step_arc_cells : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ) (c : TurmiteLean.Cell),
  (∃ a, TurmiteLean.Phase3.ReturnArcSupport T F h γ I a ∧ (F.switchConfiguration T).arcCell a = c) ↔
    TurmiteLean.Phase3.ReturnStepSupport T F h γ I c
```

</details>

<details>
<summary><code>return_step_end_support</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:93](../TurmiteLean/Phase3/GammaReturnSupport.lean#L93). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.return_step_end_support : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.ReturnExchangedSupport T F h γ I (TurmiteLean.Phase3.intervalEndCell T F h I.val)
```

</details>

<details>
<summary><code>return_step_local_inside</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:97](../TurmiteLean/Phase3/GammaReturnSupport.lean#L97). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.return_step_local_inside : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ) (c : TurmiteLean.Cell),
  TurmiteLean.Phase3.ReturnExchangedSupport T F h γ I c → F.Contains c
```

</details>

<details>
<summary><code>return_step_raw_outside</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:101](../TurmiteLean/Phase3/GammaReturnSupport.lean#L101). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.return_step_raw_outside : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ) (c : TurmiteLean.Cell),
  TurmiteLean.Phase3.ReturnSegmentSupport T F h γ I c → ¬F.Contains c
```

</details>

<details>
<summary><code>gamma_geometry_labels_cover</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:119](../TurmiteLean/Phase3/GammaReturnSupport.lean#L119). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_geometry_labels_cover : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ), I ∈ TurmiteLean.Phase3.gammaGeometryLabels T F h γ
```

</details>

<details>
<summary><code>interval_geometry_cells_exact</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:127](../TurmiteLean/Phase3/GammaReturnSupport.lean#L127). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interval_geometry_cells_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h) (c : TurmiteLean.Cell),
  TurmiteLean.Phase3.IntervalCellContribution T F h J c ↔ c ∈ TurmiteLean.Phase3.intervalGeometryCells T F h J
```

</details>

<details>
<summary><code>gamma_return_support_finite</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:136](../TurmiteLean/Phase3/GammaReturnSupport.lean#L136). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_support_finite : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  TurmiteLean.BoundingBox.FiniteSupport (TurmiteLean.Phase3.GammaReturnSupport T F h γ star O)
```

</details>

<details>
<summary><code>gamma_return_support_union</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:146](../TurmiteLean/Phase3/GammaReturnSupport.lean#L146). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_support_union : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (c : TurmiteLean.Cell),
  TurmiteLean.Phase3.GammaReturnSupport T F h γ star O c ↔
    TurmiteLean.Phase3.GammaReturnSegmentSupport T F h γ star O c ∨
      TurmiteLean.Phase3.GammaReturnExchangedSupport T F h γ star O c
```

</details>

<details>
<summary><code>gamma_return_support_representative</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:151](../TurmiteLean/Phase3/GammaReturnSupport.lean#L151). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_support_representative : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (I J : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.GammaReturnOrbit T F h γ star I J →
    ∀ (c : TurmiteLean.Cell),
      TurmiteLean.Phase3.GammaReturnSupport T F h γ star (TurmiteLean.Phase3.gammaReturnClass T F h γ star I) c ↔
        TurmiteLean.Phase3.GammaReturnSupport T F h γ star (TurmiteLean.Phase3.gammaReturnClass T F h γ star J) c
```

</details>

<details>
<summary><code>gamma_return_exchanged_support_nonempty</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:155](../TurmiteLean/Phase3/GammaReturnSupport.lean#L155). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_exchanged_support_nonempty : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  ∃ c, TurmiteLean.Phase3.GammaReturnExchangedSupport T F h γ star O c
```

</details>

<details>
<summary><code>gamma_return_terminal</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:159](../TurmiteLean/Phase3/GammaReturnSupport.lean#L159). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_terminal : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase2.currentIntervalPower T F h (F.switchConfiguration T) (TurmiteLean.Phase3.gammaReturnTime T F h γ I)
      I.val =
    ((TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).toFun I).val
```

</details>

<details>
<summary><code>final_native_power_class</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:169](../TurmiteLean/Phase3/GammaReturnSupport.lean#L169). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_native_power_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h) (n : Nat),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T)
      (TurmiteLean.Phase2.currentIntervalPower T F h (F.switchConfiguration T) n J) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J
```

</details>

<details>
<summary><code>gamma_return_step_label_class</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:174](../TurmiteLean/Phase3/GammaReturnSupport.lean#L174). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_step_label_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ) (k : TurmiteLean.Phase3.GammaReturnStepIndex T F h γ I),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T)
      (TurmiteLean.Phase3.returnStepInterval T F h γ I k) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) I.val
```

</details>

<details>
<summary><code>gamma_return_departures_cover</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:178](../TurmiteLean/Phase3/GammaReturnSupport.lean#L178). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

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

</details>

<details>
<summary><code>gamma_return_support_iff_full</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:197](../TurmiteLean/Phase3/GammaReturnSupport.lean#L197). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_support_iff_full : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (c : TurmiteLean.Cell),
  TurmiteLean.Phase3.GammaReturnSupport T F h γ star O c ↔
    TurmiteLean.Phase3.FullNativeSupport T F h (TurmiteLean.Phase3.gammaReturnToFinal T F h γ star O) c
```

</details>

<details>
<summary><code>final_native_power_eq_interval</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:208](../TurmiteLean/Phase3/GammaReturnSupport.lean#L208). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_native_power_eq_interval : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (n : Nat) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalPower T F h (F.switchConfiguration T) n J =
    TurmiteLean.Phase2.intervalPower T F h n J
```

</details>

<details>
<summary><code>final_native_relation_iff_interval</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:214](../TurmiteLean/Phase3/GammaReturnSupport.lean#L214). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_native_relation_iff_interval : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (J K : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h (F.switchConfiguration T) J K ↔
    TurmiteLean.Phase2.IntervalOrbit T F h J K
```

</details>

<details>
<summary><code>final_native_interval_left_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:228](../TurmiteLean/Phase3/GammaReturnSupport.lean#L228). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_native_interval_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (H : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T)),
  TurmiteLean.Phase3.intervalToFinalNative T F h (TurmiteLean.Phase3.finalNativeToInterval T F h H) = H
```

</details>

<details>
<summary><code>final_native_interval_right_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:232](../TurmiteLean/Phase3/GammaReturnSupport.lean#L232). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_native_interval_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  TurmiteLean.Phase3.finalNativeToInterval T F h (TurmiteLean.Phase3.intervalToFinalNative T F h O) = O
```

</details>

<details>
<summary><code>final_native_interval_class</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:243](../TurmiteLean/Phase3/GammaReturnSupport.lean#L243). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_native_interval_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  (TurmiteLean.Phase3.finalNativeIntervalBijection T F h).toFun
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J) =
    TurmiteLean.Phase2.intervalOrbitClass T F h J
```

</details>

<details>
<summary><code>final_native_support_iff_D3</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:246](../TurmiteLean/Phase3/GammaReturnSupport.lean#L246). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_native_support_iff_D3 : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (H : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) (c : TurmiteLean.Cell),
  TurmiteLean.Phase3.FullNativeSupport T F h H c ↔
    TurmiteLean.Phase2.OrbitSupport T F h ((TurmiteLean.Phase3.finalNativeIntervalBijection T F h).toFun H) c
```

</details>

<details>
<summary><code>final_native_reconstruction_coherent</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:256](../TurmiteLean/Phase3/GammaReturnSupport.lean#L256). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_native_reconstruction_coherent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (H : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T)),
  (TurmiteLean.Phase2.intervalOrbitReconstructionBijection T F h).toFun
      ((TurmiteLean.Phase3.finalNativeIntervalBijection T F h).toFun H) =
    (TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection T F h (F.switchConfiguration T) ⋯).toFun H
```

</details>

<details>
<summary><code>gamma_return_support_reconstruction</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupport.lean:265](../TurmiteLean/Phase3/GammaReturnSupport.lean#L265). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL core/supporting lemma. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_return_support_reconstruction : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star) (c : TurmiteLean.Cell),
  TurmiteLean.Phase3.GammaReturnSupport T F h γ star O c ↔
    (F.switchConfiguration T).CurveSupport ((TurmiteLean.Phase3.gammaReturnAffectedBijection T F h γ star).toFun O).val
      c
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.blank_departures</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:9](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L9). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.blank_departures : TurmiteLean.Phase3.returnLabels
      TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0)
      TurmiteLean.Phase3.GammaReturnExamples.blankGammaInterval =
    [TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 0,
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 1] ∧
  (TurmiteLean.Phase3.gammaReturnPermutation TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
          (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) ⋯).toFun
      TurmiteLean.Phase3.GammaReturnExamples.blankGammaInterval =
    TurmiteLean.Phase3.GammaReturnExamples.blankGammaInterval
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.shared_departures</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:17](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L17). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.shared_departures : ∀ (i : Fin 2),
  TurmiteLean.Phase3.returnLabels TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
      (TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval i) =
    [(TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval i).val]
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.adjacent_departures</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:20](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L20). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.adjacent_departures : ∀ (i : Fin 4)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i = true),
  TurmiteLean.Phase3.returnLabels TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
      (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi) =
    [TurmiteLean.Phase2.SwitchExamples.adjInterval i,
      TurmiteLean.Phase2.SwitchExamples.adjInterval (TurmiteLean.Phase2.SwitchExamples.piXY i)]
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.c1_departures</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:26](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L26). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.c1_departures : ∀ (i : Fin 4)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.c1GammaFlag i = true),
  TurmiteLean.Phase3.returnLabels TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma (TurmiteLean.Phase3.GammaReturnExamples.c1GammaInterval i hi) =
    [TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i,
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1FinalNext i)]
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.triple_departures</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:31](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L31). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.triple_departures : ∀ (i : Fin 6)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.tripleGammaFlag i = true),
  TurmiteLean.Phase3.returnLabels TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma
      (TurmiteLean.Phase3.GammaReturnExamples.tripleGammaInterval i hi) =
    [TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates i,
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleFinalNext i)]
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.two_piece_departures</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:37](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L37). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.two_piece_departures : ∀ (i : Fin 6)
  (hi : TurmiteLean.Phase3.GammaReturnExamples.twoPieceGammaFlag i = true),
  TurmiteLean.Phase3.returnLabels TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
      (TurmiteLean.Phase3.GammaReturnExamples.twoPieceInterval i hi) =
    if i = 0 ∨ i = 1 then
      [TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates i]
    else
      [TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates i,
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleInterval TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
          (TurmiteLean.Phase3.GammaReturnExamples.twoPieceFinalNext i)]
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.adjacent_empty_still_contributes</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:48](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L48). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.adjacent_empty_still_contributes : (∀ (c : TurmiteLean.Cell),
    ¬TurmiteLean.Phase2.IntervalSupport TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase2.SwitchExamples.adjInterval 3) c) ∧
  TurmiteLean.Phase3.ReturnExchangedSupport TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
    (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval 3 ⋯) (1, 0)
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.blank_north_missing_negative</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:55](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L55). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.blank_north_missing_negative : ¬TurmiteLean.Phase2.IntervalSupport
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 0) (-1, 0)
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.blank_south_has_negative</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:63](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L63). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.blank_south_has_negative : TurmiteLean.Phase2.IntervalSupport
  TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
  (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 1) (-1, 0)
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.gamma_only_raw_insufficient</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:68](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L68). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.gamma_only_raw_insufficient : TurmiteLean.Phase3.GammaReturnSupport
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
    (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) ⋯
    (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) ⋯
      TurmiteLean.Phase3.GammaReturnExamples.blankGammaInterval)
    (-1, 0) ∧
  ¬∃ I,
      TurmiteLean.Phase2.IntervalSupport TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        I.val (-1, 0)
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.shared_distinct_arcs_same_coordinate</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:80](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L80). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.shared_distinct_arcs_same_coordinate : TurmiteLean.Phase3.returnStepArc
      TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
      (TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval 0) ⟨0, ⋯⟩ ≠
    TurmiteLean.Phase3.returnStepArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
      (TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval 1) ⟨0, ⋯⟩ ∧
  TurmiteLean.Phase3.returnStepSite TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
      (TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval 0) ⟨0, ⋯⟩ =
    TurmiteLean.Phase3.returnStepSite TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
      (TurmiteLean.Phase3.GammaStarExamples.singleSharedInterval 1) ⟨0, ⋯⟩
```

</details>

<details>
<summary><code>GammaReturnSupportExamples.c1_separate_support_classes</code></summary>

Source: [TurmiteLean/Phase3/GammaReturnSupportExamples.lean:93](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L93). D5b.5b S1. Supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5; MECHANISM lines 17645–17649,17851–17864,17946–17949.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaReturnSupportExamples.c1_separate_support_classes : ∃ O P,
  O ≠ P ∧
    TurmiteLean.Phase3.gammaReturnToPieceComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star O =
        TurmiteLean.Phase3.gammaReturnToPieceComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star P ∧
      ∀ (c : TurmiteLean.Cell),
        TurmiteLean.Phase3.GammaReturnSupport TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
            TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
            TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star O c ↔
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.switchConfiguration
                TurmiteLean.Phase3.InteractionBlocksExamples.c1Old).CurveSupport
            ((TurmiteLean.Phase3.gammaReturnAffectedBijection TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
                    TurmiteLean.Phase3.InteractionBlocksExamples.c1F
                    TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
                    TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star).toFun
                O).val
            c
```

</details>

<details>
<summary><code>GammaSlotExamples.unary_occupied_slot</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:8](../TurmiteLean/Phase3/GammaSlotExamples.lean#L8). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.unary_occupied_slot : TurmiteLean.Phase3.CompanionSlotPredicate
  TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
  (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) TurmiteLean.Phase3.GammaStarExamples.singleBlankCompanion
  (TurmiteLean.Phase3.gammaIncoming TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
    (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) TurmiteLean.Phase3.GammaStarExamples.singleBlankSite)
```

</details>

<details>
<summary><code>GammaSlotExamples.unary_slot_rotation_identity</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:11](../TurmiteLean/Phase3/GammaSlotExamples.lean#L11). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.unary_slot_rotation_identity : ∀
  (I :
    TurmiteLean.Phase3.GammaInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0)),
  (TurmiteLean.Phase3.companionSlotRotation TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
          (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) ⋯
          TurmiteLean.Phase3.GammaStarExamples.singleBlankCompanion).toFun
      I =
    I
```

</details>

<details>
<summary><code>GammaSlotExamples.c1_slots_distinct</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:18](../TurmiteLean/Phase3/GammaSlotExamples.lean#L18). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.c1_slots_distinct : TurmiteLean.Phase3.gammaIncoming
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
    TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.GammaStarExamples.c1Gamma
    TurmiteLean.Phase3.GammaStarExamples.c1SingleX ≠
  TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
    TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
    TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleY
```

</details>

<details>
<summary><code>GammaSlotExamples.c1_slot_rotation</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:24](../TurmiteLean/Phase3/GammaSlotExamples.lean#L24). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.c1_slot_rotation : (TurmiteLean.Phase3.companionSlotRotation
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
          TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.GammaStarExamples.c1Gamma
          TurmiteLean.Phase3.GammaStarExamples.c1_star TurmiteLean.Phase3.GammaStarExamples.c1Companion).toFun
      (TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleX) =
    TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleY ∧
  (TurmiteLean.Phase3.companionSlotRotation TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star
          TurmiteLean.Phase3.GammaStarExamples.c1Companion).toFun
      (TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleY) =
    TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleX
```

</details>

<details>
<summary><code>GammaSlotExamples.c1_product_uses_one_companion</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:35](../TurmiteLean/Phase3/GammaSlotExamples.lean#L35). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.c1_product_uses_one_companion : TurmiteLean.Phase3.companionEnumeration
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
    TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.GammaStarExamples.c1Gamma =
  [TurmiteLean.Phase3.GammaStarExamples.c1Companion]
```

</details>

<details>
<summary><code>GammaSlotExamples.adjacent_identical_support_disjoint_slots</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:53](../TurmiteLean/Phase3/GammaSlotExamples.lean#L53). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.adjacent_identical_support_disjoint_slots : TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionX ≠
    TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionY ∧
  ∀
    (I :
      TurmiteLean.Phase3.GammaInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)),
    TurmiteLean.Phase3.CompanionSlotPredicate TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
        ⋯ (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionX
        I →
      ¬TurmiteLean.Phase3.CompanionSlotPredicate TurmiteLean.GeometricExamples.blank
          TurmiteLean.GeometricExamples.adjacent ⋯ (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
          TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionY I
```

</details>

<details>
<summary><code>GammaSlotExamples.adjacent_empty_slot</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:59](../TurmiteLean/Phase3/GammaSlotExamples.lean#L59). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.adjacent_empty_slot : (TurmiteLean.Phase3.gammaIncoming
        TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
        TurmiteLean.Phase3.GammaStarExamples.adjacentSingleY).val =
    TurmiteLean.Phase2.SwitchExamples.adjInterval 3 ∧
  TurmiteLean.SegmentExtraction.FirstReturn TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
    (TurmiteLean.Phase2.SwitchExamples.adjEntry 3).val TurmiteLean.GeometricExamples.adjacentEast 0
```

</details>

<details>
<summary><code>GammaSlotExamples.triple_slot_rotation</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:64](../TurmiteLean/Phase3/GammaSlotExamples.lean#L64). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.triple_slot_rotation : ∀ (i : Fin 3),
  (TurmiteLean.Phase3.companionSlotRotation TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma TurmiteLean.Phase3.GammaPhysicalExamples.triple_star
          TurmiteLean.Phase3.GammaPhysicalExamples.tripleCompanion).toFun
      (TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleSingle i)) =
    TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.GammaPhysicalExamples.tripleOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.triple_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleGamma
      (TurmiteLean.Phase3.GammaPhysicalExamples.tripleSingle
        (TurmiteLean.Phase3.GammaPhysicalExamples.tripleNextSite i))
```

</details>

<details>
<summary><code>GammaSlotExamples.two_piece_site_rotation_y</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:71](../TurmiteLean/Phase3/GammaSlotExamples.lean#L71). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.two_piece_site_rotation_y : (TurmiteLean.Phase3.companionSiteRotation
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceCompanion).toFun
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSiteY =
  TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSiteZ
```

</details>

<details>
<summary><code>GammaSlotExamples.two_piece_site_rotation_z</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:82](../TurmiteLean/Phase3/GammaSlotExamples.lean#L82). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.two_piece_site_rotation_z : (TurmiteLean.Phase3.companionSiteRotation
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
        TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceCompanion).toFun
    TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSiteZ =
  TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSiteY
```

</details>

<details>
<summary><code>GammaSlotExamples.two_piece_slot_rotation</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:96](../TurmiteLean/Phase3/GammaSlotExamples.lean#L96). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.two_piece_slot_rotation : (TurmiteLean.Phase3.companionSlotRotation
          TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld TurmiteLean.Phase3.GammaPhysicalExamples.tripleF
          TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
          TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_star
          TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceCompanion).toFun
      (TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
        TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma
        TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleY) =
    TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleZ ∧
  TurmiteLean.Phase3.sitePiece TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleY ≠
    TurmiteLean.Phase3.sitePiece TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceOld
      TurmiteLean.Phase3.GammaPhysicalExamples.tripleF TurmiteLean.Phase3.GammaPhysicalExamples.two_piece_terminates
      TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceGamma TurmiteLean.Phase3.GammaPhysicalExamples.twoPieceSingleZ
```

</details>

<details>
<summary><code>GammaSlotExamples.shared_no_companion_product</code></summary>

Source: [TurmiteLean/Phase3/GammaSlotExamples.lean:105](../TurmiteLean/Phase3/GammaSlotExamples.lean#L105). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaSlotExamples.shared_no_companion_product : ∀
  (I :
    TurmiteLean.Phase3.GammaInterval TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma),
  TurmiteLean.Phase3.companionEnumeration TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma =
      [] ∧
    (TurmiteLean.Phase3.companionSlotProduct TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
            TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
            TurmiteLean.Phase3.GammaStarExamples.single_shared_star).toFun
        I =
      I
```

</details>

<details>
<summary><code>gamma_slot_end</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:8](../TurmiteLean/Phase3/GammaSlots.lean#L8). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_slot_end : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase2.intervalEnd T F h (TurmiteLean.Phase3.gammaIncoming T F h γ x).val =
    TurmiteLean.Phase3.gammaVisit T F h γ x
```

</details>

<details>
<summary><code>gamma_slot_cell</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:12](../TurmiteLean/Phase3/GammaSlots.lean#L12). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_slot_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  (TurmiteLean.Phase2.intervalEnd T F h (TurmiteLean.Phase3.gammaIncoming T F h γ x).val).val.cell = x.val
```

</details>

<details>
<summary><code>gammaIncoming_injective</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:17](../TurmiteLean/Phase3/GammaSlots.lean#L17). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gammaIncoming_injective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {x y : TurmiteLean.Phase3.SingleSite T F h γ},
  TurmiteLean.Phase3.gammaIncoming T F h γ x = TurmiteLean.Phase3.gammaIncoming T F h γ y → x = y
```

</details>

<details>
<summary><code>companion_site_slot_injective</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:33](../TurmiteLean/Phase3/GammaSlots.lean#L33). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_site_slot_injective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (K : TurmiteLean.Phase3.Companion T F h γ) {x y : TurmiteLean.Phase3.CompanionSite T F h γ K},
  TurmiteLean.Phase3.companionSiteToSlot T F h γ K x = TurmiteLean.Phase3.companionSiteToSlot T F h γ K y → x = y
```

</details>

<details>
<summary><code>companion_site_slot_surjective</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:37](../TurmiteLean/Phase3/GammaSlots.lean#L37). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_site_slot_surjective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (K : TurmiteLean.Phase3.Companion T F h γ) (I : TurmiteLean.Phase3.CompanionSlot T F h γ K),
  ∃ x, TurmiteLean.Phase3.companionSiteToSlot T F h γ K x = I
```

</details>

<details>
<summary><code>companion_slot_left_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:47](../TurmiteLean/Phase3/GammaSlots.lean#L47). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (K : TurmiteLean.Phase3.Companion T F h γ) (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
  (TurmiteLean.Phase3.companionSlotBijection T F h γ K).invFun
      ((TurmiteLean.Phase3.companionSlotBijection T F h γ K).toFun x) =
    x
```

</details>

<details>
<summary><code>companion_slot_right_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:51](../TurmiteLean/Phase3/GammaSlots.lean#L51). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (K : TurmiteLean.Phase3.Companion T F h γ) (I : TurmiteLean.Phase3.CompanionSlot T F h γ K),
  (TurmiteLean.Phase3.companionSlotBijection T F h γ K).toFun
      ((TurmiteLean.Phase3.companionSlotBijection T F h γ K).invFun I) =
    I
```

</details>

<details>
<summary><code>companion_slot_disjoint</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:55](../TurmiteLean/Phase3/GammaSlots.lean#L55). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_disjoint : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (K L : TurmiteLean.Phase3.Companion T F h γ),
  K ≠ L →
    ∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ),
      TurmiteLean.Phase3.CompanionSlotPredicate T F h γ K I → ¬TurmiteLean.Phase3.CompanionSlotPredicate T F h γ L I
```

</details>

<details>
<summary><code>gamma_single_slot_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:61](../TurmiteLean/Phase3/GammaSlots.lean#L61). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_single_slot_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (∃ x, TurmiteLean.Phase3.gammaIncoming T F h γ x = I) ↔
    TurmiteLean.Phase3.SinglePredicate T F h γ (TurmiteLean.Phase2.intervalEnd T F h I.val).val.cell
```

</details>

<details>
<summary><code>gamma_end_self_or_single</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:77](../TurmiteLean/Phase3/GammaSlots.lean#L77). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_end_self_or_single : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.SelfPredicate T F h γ (TurmiteLean.Phase2.intervalEnd T F h I.val).val.cell ∨
    TurmiteLean.Phase3.SinglePredicate T F h γ (TurmiteLean.Phase2.intervalEnd T F h I.val).val.cell
```

</details>

<details>
<summary><code>gamma_off_slots_self</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:97](../TurmiteLean/Phase3/GammaSlots.lean#L97). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_off_slots_self : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (¬∃ x, TurmiteLean.Phase3.gammaIncoming T F h γ x = I) →
    TurmiteLean.Phase3.SelfPredicate T F h γ (TurmiteLean.Phase2.intervalEnd T F h I.val).val.cell
```

</details>

<details>
<summary><code>companion_slot_forward_off</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:120](../TurmiteLean/Phase3/GammaSlots.lean#L120). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_forward_off : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  ¬TurmiteLean.Phase3.CompanionSlotPredicate T F h γ K I → TurmiteLean.Phase3.companionSlotForward T F h γ star K I = I
```

</details>

<details>
<summary><code>companion_slot_backward_off</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:125](../TurmiteLean/Phase3/GammaSlots.lean#L125). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_backward_off : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  ¬TurmiteLean.Phase3.CompanionSlotPredicate T F h γ K I → TurmiteLean.Phase3.companionSlotBackward T F h γ star K I = I
```

</details>

<details>
<summary><code>companion_slot_forward_hit</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:130](../TurmiteLean/Phase3/GammaSlots.lean#L130). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_forward_hit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (I : TurmiteLean.Phase3.CompanionSlot T F h γ K),
  TurmiteLean.Phase3.companionSlotForward T F h γ star K I.val =
    ((TurmiteLean.Phase3.companionSlotCarrierRotation T F h γ star K).toFun I).val
```

</details>

<details>
<summary><code>companion_slot_backward_hit</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:135](../TurmiteLean/Phase3/GammaSlots.lean#L135). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_backward_hit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (I : TurmiteLean.Phase3.CompanionSlot T F h γ K),
  TurmiteLean.Phase3.companionSlotBackward T F h γ star K I.val =
    ((TurmiteLean.Phase3.companionSlotCarrierRotation T F h γ star K).invFun I).val
```

</details>

<details>
<summary><code>companion_slot_rotation_left_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:140](../TurmiteLean/Phase3/GammaSlots.lean#L140). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_rotation_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.companionSlotBackward T F h γ star K (TurmiteLean.Phase3.companionSlotForward T F h γ star K I) = I
```

</details>

<details>
<summary><code>companion_slot_rotation_right_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:149](../TurmiteLean/Phase3/GammaSlots.lean#L149). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_rotation_right_inv : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (K : TurmiteLean.Phase3.Companion T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.companionSlotForward T F h γ star K (TurmiteLean.Phase3.companionSlotBackward T F h γ star K I) = I
```

</details>

<details>
<summary><code>companion_slot_rotation_on</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:164](../TurmiteLean/Phase3/GammaSlots.lean#L164). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_rotation_on : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
  (TurmiteLean.Phase3.companionSlotRotation T F h γ star K).toFun (TurmiteLean.Phase3.gammaIncoming T F h γ x.val) =
    TurmiteLean.Phase3.gammaIncoming T F h γ ((TurmiteLean.Phase3.companionSiteRotation T F h γ star K).toFun x).val
```

</details>

<details>
<summary><code>companion_slot_rotation_inverse_on</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:174](../TurmiteLean/Phase3/GammaSlots.lean#L174). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_rotation_inverse_on : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (K : TurmiteLean.Phase3.Companion T F h γ) (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
  (TurmiteLean.Phase3.companionSlotRotation T F h γ star K).invFun (TurmiteLean.Phase3.gammaIncoming T F h γ x.val) =
    TurmiteLean.Phase3.gammaIncoming T F h γ ((TurmiteLean.Phase3.companionSiteRotation T F h γ star K).invFun x).val
```

</details>

<details>
<summary><code>companion_slot_rotation_off</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:184](../TurmiteLean/Phase3/GammaSlots.lean#L184). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_rotation_off : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  ¬TurmiteLean.Phase3.CompanionSlotPredicate T F h γ K I →
    (TurmiteLean.Phase3.companionSlotRotation T F h γ star K).toFun I = I
```

</details>

<details>
<summary><code>companion_slot_rotation_inverse_off</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:188](../TurmiteLean/Phase3/GammaSlots.lean#L188). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_rotation_inverse_off : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (K : TurmiteLean.Phase3.Companion T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  ¬TurmiteLean.Phase3.CompanionSlotPredicate T F h γ K I →
    (TurmiteLean.Phase3.companionSlotRotation T F h γ star K).invFun I = I
```

</details>

<details>
<summary><code>companion_slot_rotation_preserves_slots</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:192](../TurmiteLean/Phase3/GammaSlots.lean#L192). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_rotation_preserves_slots : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (K : TurmiteLean.Phase3.Companion T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.CompanionSlotPredicate T F h γ K
      ((TurmiteLean.Phase3.companionSlotRotation T F h γ star K).toFun I) ↔
    TurmiteLean.Phase3.CompanionSlotPredicate T F h γ K I
```

</details>

<details>
<summary><code>companion_slot_rotation_eq_id_of_sites_fixed</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:204](../TurmiteLean/Phase3/GammaSlots.lean#L204). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_rotation_eq_id_of_sites_fixed : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (K : TurmiteLean.Phase3.Companion T F h γ),
  (∀ (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
      (TurmiteLean.Phase3.companionSiteRotation T F h γ star K).toFun x = x) →
    ∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ),
      (TurmiteLean.Phase3.companionSlotRotation T F h γ star K).toFun I = I
```

</details>

<details>
<summary><code>companion_slot_inverse_preserves_slots</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:213](../TurmiteLean/Phase3/GammaSlots.lean#L213). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_inverse_preserves_slots : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (K : TurmiteLean.Phase3.Companion T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.CompanionSlotPredicate T F h γ K
      ((TurmiteLean.Phase3.companionSlotRotation T F h γ star K).invFun I) ↔
    TurmiteLean.Phase3.CompanionSlotPredicate T F h γ K I
```

</details>

<details>
<summary><code>companion_slot_rotations_commute</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:219](../TurmiteLean/Phase3/GammaSlots.lean#L219). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_rotations_commute : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K L : TurmiteLean.Phase3.Companion T F h γ),
  K ≠ L →
    ∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ),
      (TurmiteLean.Phase3.companionSlotRotation T F h γ star K).toFun
          ((TurmiteLean.Phase3.companionSlotRotation T F h γ star L).toFun I) =
        (TurmiteLean.Phase3.companionSlotRotation T F h γ star L).toFun
          ((TurmiteLean.Phase3.companionSlotRotation T F h γ star K).toFun I)
```

</details>

<details>
<summary><code>companion_slot_rotations_commute_all</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:235](../TurmiteLean/Phase3/GammaSlots.lean#L235). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_rotations_commute_all : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (K L : TurmiteLean.Phase3.Companion T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.companionSlotRotation T F h γ star K).toFun
      ((TurmiteLean.Phase3.companionSlotRotation T F h γ star L).toFun I) =
    (TurmiteLean.Phase3.companionSlotRotation T F h γ star L).toFun
      ((TurmiteLean.Phase3.companionSlotRotation T F h γ star K).toFun I)
```

</details>

<details>
<summary><code>slot_erase_dups_nodup</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:244](../TurmiteLean/Phase3/GammaSlots.lean#L244). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
@TurmiteLean.Phase3.slot_erase_dups_nodup : ∀ {A : Type u_1} [inst : BEq A] [LawfulBEq A] (xs : List A),
  xs.eraseDups.Nodup
```

</details>

<details>
<summary><code>all_single_sites_mem</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:269](../TurmiteLean/Phase3/GammaSlots.lean#L269). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.all_single_sites_mem : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ), x ∈ TurmiteLean.Phase3.allSingleSites T F h γ
```

</details>

<details>
<summary><code>companion_enumeration_nodup</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:280](../TurmiteLean/Phase3/GammaSlots.lean#L280). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_enumeration_nodup : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  (TurmiteLean.Phase3.companionEnumeration T F h γ).Nodup
```

</details>

<details>
<summary><code>companion_enumeration_mem</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:285](../TurmiteLean/Phase3/GammaSlots.lean#L285). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_enumeration_mem : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (K : TurmiteLean.Phase3.Companion T F h γ), K ∈ TurmiteLean.Phase3.companionEnumeration T F h γ
```

</details>

<details>
<summary><code>companion_slot_product_cons</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:295](../TurmiteLean/Phase3/GammaSlots.lean#L295). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_cons : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (L : List (TurmiteLean.Phase3.Companion T F h γ)) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.companionSlotProductFor T F h γ star (K :: L)).toFun I =
    (TurmiteLean.Phase3.companionSlotRotation T F h γ star K).toFun
      ((TurmiteLean.Phase3.companionSlotProductFor T F h γ star L).toFun I)
```

</details>

<details>
<summary><code>companion_slot_product_inverse_cons</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:299](../TurmiteLean/Phase3/GammaSlots.lean#L299). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_inverse_cons : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (K : TurmiteLean.Phase3.Companion T F h γ) (L : List (TurmiteLean.Phase3.Companion T F h γ))
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.companionSlotProductFor T F h γ star (K :: L)).invFun I =
    (TurmiteLean.Phase3.companionSlotProductFor T F h γ star L).invFun
      ((TurmiteLean.Phase3.companionSlotRotation T F h γ star K).invFun I)
```

</details>

<details>
<summary><code>companion_slot_product_order</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:303](../TurmiteLean/Phase3/GammaSlots.lean#L303). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_order : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) {L M : List (TurmiteLean.Phase3.Companion T F h γ)},
  L.Perm M →
    ∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ),
      (TurmiteLean.Phase3.companionSlotProductFor T F h γ star L).toFun I =
        (TurmiteLean.Phase3.companionSlotProductFor T F h γ star M).toFun I
```

</details>

<details>
<summary><code>companion_slot_product_inverse_order</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:311](../TurmiteLean/Phase3/GammaSlots.lean#L311). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_inverse_order : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  {L M : List (TurmiteLean.Phase3.Companion T F h γ)},
  L.Perm M →
    ∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ),
      (TurmiteLean.Phase3.companionSlotProductFor T F h γ star L).invFun I =
        (TurmiteLean.Phase3.companionSlotProductFor T F h γ star M).invFun I
```

</details>

<details>
<summary><code>companion_slot_product_left_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:320](../TurmiteLean/Phase3/GammaSlots.lean#L320). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.companionSlotProduct T F h γ star).invFun
      ((TurmiteLean.Phase3.companionSlotProduct T F h γ star).toFun I) =
    I
```

</details>

<details>
<summary><code>companion_slot_product_right_inv</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:324](../TurmiteLean/Phase3/GammaSlots.lean#L324). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.companionSlotProduct T F h γ star).toFun
      ((TurmiteLean.Phase3.companionSlotProduct T F h γ star).invFun I) =
    I
```

</details>

<details>
<summary><code>companion_slot_product_complete</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:328](../TurmiteLean/Phase3/GammaSlots.lean#L328). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_complete : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (L : List (TurmiteLean.Phase3.Companion T F h γ)),
  L.Nodup →
    (∀ (K : TurmiteLean.Phase3.Companion T F h γ), K ∈ L) →
      TurmiteLean.Phase3.companionSlotProductFor T F h γ star L = TurmiteLean.Phase3.companionSlotProduct T F h γ star
```

</details>

<details>
<summary><code>companion_slot_other_companion</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:335](../TurmiteLean/Phase3/GammaSlots.lean#L335). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_other_companion : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K L : TurmiteLean.Phase3.Companion T F h γ),
  K ≠ L →
    ∀ (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
      (TurmiteLean.Phase3.companionSlotRotation T F h γ star L).toFun (TurmiteLean.Phase3.gammaIncoming T F h γ x.val) =
        TurmiteLean.Phase3.gammaIncoming T F h γ x.val
```

</details>

<details>
<summary><code>companion_slot_product_away</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:340](../TurmiteLean/Phase3/GammaSlots.lean#L340). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_away : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (L : List (TurmiteLean.Phase3.Companion T F h γ)),
  ¬K ∈ L →
    ∀ (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
      (TurmiteLean.Phase3.companionSlotProductFor T F h γ star L).toFun
          (TurmiteLean.Phase3.gammaIncoming T F h γ x.val) =
        TurmiteLean.Phase3.gammaIncoming T F h γ x.val
```

</details>

<details>
<summary><code>companion_slot_product_for_on</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:349](../TurmiteLean/Phase3/GammaSlots.lean#L349). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_for_on : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (L : List (TurmiteLean.Phase3.Companion T F h γ)),
  L.Nodup →
    ∀ (K : TurmiteLean.Phase3.Companion T F h γ),
      K ∈ L →
        ∀ (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
          (TurmiteLean.Phase3.companionSlotProductFor T F h γ star L).toFun
              (TurmiteLean.Phase3.gammaIncoming T F h γ x.val) =
            TurmiteLean.Phase3.gammaIncoming T F h γ
              ((TurmiteLean.Phase3.companionSiteRotation T F h γ star K).toFun x).val
```

</details>

<details>
<summary><code>companion_slot_product_on</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:363](../TurmiteLean/Phase3/GammaSlots.lean#L363). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_on : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (K : TurmiteLean.Phase3.Companion T F h γ)
  (x : TurmiteLean.Phase3.CompanionSite T F h γ K),
  (TurmiteLean.Phase3.companionSlotProduct T F h γ star).toFun (TurmiteLean.Phase3.gammaIncoming T F h γ x.val) =
    TurmiteLean.Phase3.gammaIncoming T F h γ ((TurmiteLean.Phase3.companionSiteRotation T F h γ star K).toFun x).val
```

</details>

<details>
<summary><code>companion_slot_product_for_off</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:369](../TurmiteLean/Phase3/GammaSlots.lean#L369). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_for_off : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (L : List (TurmiteLean.Phase3.Companion T F h γ))
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (¬∃ x, TurmiteLean.Phase3.gammaIncoming T F h γ x = I) →
    (TurmiteLean.Phase3.companionSlotProductFor T F h γ star L).toFun I = I
```

</details>

<details>
<summary><code>companion_slot_product_off</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:378](../TurmiteLean/Phase3/GammaSlots.lean#L378). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_off : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (¬∃ x, TurmiteLean.Phase3.gammaIncoming T F h γ x = I) →
    (TurmiteLean.Phase3.companionSlotProduct T F h γ star).toFun I = I
```

</details>

<details>
<summary><code>companion_enumeration_empty</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:382](../TurmiteLean/Phase3/GammaSlots.lean#L382). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_enumeration_empty : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  (∀ (K : TurmiteLean.Phase3.Companion T F h γ), False) → TurmiteLean.Phase3.companionEnumeration T F h γ = []
```

</details>

<details>
<summary><code>companion_slot_product_no_companions</code></summary>

Source: [TurmiteLean/Phase3/GammaSlots.lean:387](../TurmiteLean/Phase3/GammaSlots.lean#L387). D5b.4c-b R1. Supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_slot_product_no_companions : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ),
  (∀ (K : TurmiteLean.Phase3.Companion T F h γ), False) →
    ∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ), (TurmiteLean.Phase3.companionSlotProduct T F h γ star).toFun I = I
```

</details>

<details>
<summary><code>owner_old_arc_at_visit</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:20](../TurmiteLean/Phase3/GammaStar.lean#L20). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.owner_old_arc_at_visit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase3.ownerOldArc T F h (TurmiteLean.Phase3.oldVisitArc T F v) = TurmiteLean.Phase3.ownerOldVisit T F h v
```

</details>

<details>
<summary><code>old_arc_owner_physical</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:26](../TurmiteLean/Phase3/GammaStar.lean#L26). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_arc_owner_physical : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (a : TurmiteLean.Phase3.OldArcInF T F),
  ((TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection T F h T ⋯).toFun
        (TurmiteLean.Phase3.ownerOldArc T F h a)).val =
    T.arcCurve a.val
```

</details>

<details>
<summary><code>owner_old_successor</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:35](../TurmiteLean/Phase3/GammaStar.lean#L35). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.owner_old_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.currentSuccessor T F h T J) =
    TurmiteLean.Phase3.ownerOld T F h J
```

</details>

<details>
<summary><code>owner_old_predecessor</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:39](../TurmiteLean/Phase3/GammaStar.lean#L39). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.owner_old_predecessor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.currentPredecessor T F h T J) =
    TurmiteLean.Phase3.ownerOld T F h J
```

</details>

<details>
<summary><code>owner_old_power</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:45](../TurmiteLean/Phase3/GammaStar.lean#L45). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.owner_old_power : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (n : Nat) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase2.currentIntervalPower T F h T n J) =
    TurmiteLean.Phase3.ownerOld T F h J
```

</details>

<details>
<summary><code>owner_old_outgoing</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:51](../TurmiteLean/Phase3/GammaStar.lean#L51). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.owner_old_outgoing : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase3.outgoingOld T F h v) = TurmiteLean.Phase3.ownerOldVisit T F h v
```

</details>

<details>
<summary><code>owner_old_end_visit</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:55](../TurmiteLean/Phase3/GammaStar.lean#L55). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.owner_old_end_visit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOldVisit T F h (TurmiteLean.Phase3.oldEndVisit T F h J) = TurmiteLean.Phase3.ownerOld T F h J
```

</details>

<details>
<summary><code>owner_old_start_visit</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:60](../TurmiteLean/Phase3/GammaStar.lean#L60). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.owner_old_start_visit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOldVisit T F h (TurmiteLean.Phase3.oldStartVisit T F h J) =
    TurmiteLean.Phase3.ownerOld T F h J
```

</details>

<details>
<summary><code>owner_old_site_first</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:84](../TurmiteLean/Phase3/GammaStar.lean#L84). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.owner_old_site_first : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase3.siteInterval T F h x false) =
    TurmiteLean.Phase3.ownerOldVisit T F h (TurmiteLean.Phase2.cellFirstEntry F x)
```

</details>

<details>
<summary><code>owner_old_site_second</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:87](../TurmiteLean/Phase3/GammaStar.lean#L87). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.owner_old_site_second : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  TurmiteLean.Phase3.ownerOld T F h (TurmiteLean.Phase3.siteInterval T F h x true) =
    TurmiteLean.Phase3.ownerOldVisit T F h (TurmiteLean.Phase2.cellSecondEntry F x)
```

</details>

<details>
<summary><code>star_iff_arc_coverage</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:90](../TurmiteLean/Phase3/GammaStar.lean#L90). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.star_iff_arc_coverage : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ ↔
    ∀ (x : F.CellIn), ∃ a, T.arcCell a.val = x.val ∧ TurmiteLean.Phase3.ownerOldArc T F h a = γ
```

</details>

<details>
<summary><code>self_not_single</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:107](../TurmiteLean/Phase3/GammaStar.lean#L107). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.self_not_single : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (x : F.CellIn),
  TurmiteLean.Phase3.SelfPredicate T F h γ x → ¬TurmiteLean.Phase3.SinglePredicate T F h γ x
```

</details>

<details>
<summary><code>star_site_classification</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:113](../TurmiteLean/Phase3/GammaStar.lean#L113). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.star_site_classification : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (x : F.CellIn),
      (TurmiteLean.Phase3.SelfPredicate T F h γ x ∨ TurmiteLean.Phase3.SinglePredicate T F h γ x) ∧
        ¬(TurmiteLean.Phase3.SelfPredicate T F h γ x ∧ TurmiteLean.Phase3.SinglePredicate T F h γ x)
```

</details>

<details>
<summary><code>single_iff_not_self</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:126](../TurmiteLean/Phase3/GammaStar.lean#L126). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_iff_not_self : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (x : F.CellIn), TurmiteLean.Phase3.SinglePredicate T F h γ x ↔ ¬TurmiteLean.Phase3.SelfPredicate T F h γ x
```

</details>

<details>
<summary><code>no_marked_old_orbit_of_empty</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:133](../TurmiteLean/Phase3/GammaStar.lean#L133). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.no_marked_old_orbit_of_empty : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h), F.cells = [] → False
```

</details>

<details>
<summary><code>gamma_visit_cell</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:145](../TurmiteLean/Phase3/GammaStar.lean#L145). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_visit_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ), (TurmiteLean.Phase3.gammaVisit T F h γ x).val.cell.val = x.val.val
```

</details>

<details>
<summary><code>companion_visit_cell</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:151](../TurmiteLean/Phase3/GammaStar.lean#L151). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_visit_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ), (TurmiteLean.Phase3.companionVisit T F h γ x).val.cell.val = x.val.val
```

</details>

<details>
<summary><code>gamma_visit_owner</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:154](../TurmiteLean/Phase3/GammaStar.lean#L154). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_visit_owner : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase3.ownerOldVisit T F h (TurmiteLean.Phase3.gammaVisit T F h γ x) = γ
```

</details>

<details>
<summary><code>companion_visit_owner_ne</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:163](../TurmiteLean/Phase3/GammaStar.lean#L163). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_visit_owner_ne : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase3.ownerOldVisit T F h (TurmiteLean.Phase3.companionVisit T F h γ x) ≠ γ
```

</details>

<details>
<summary><code>single_visits_distinct</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:174](../TurmiteLean/Phase3/GammaStar.lean#L174). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_visits_distinct : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase3.gammaVisit T F h γ x ≠ TurmiteLean.Phase3.companionVisit T F h γ x
```

</details>

<details>
<summary><code>single_arcs_distinct</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:178](../TurmiteLean/Phase3/GammaStar.lean#L178). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_arcs_distinct : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase3.oldVisitArc T F (TurmiteLean.Phase3.gammaVisit T F h γ x) ≠
    TurmiteLean.Phase3.oldVisitArc T F (TurmiteLean.Phase3.companionVisit T F h γ x)
```

</details>

<details>
<summary><code>companion_visit_opposite</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:182](../TurmiteLean/Phase3/GammaStar.lean#L182). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.companion_visit_opposite : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase2.oppositeEntry F (TurmiteLean.Phase3.companionVisit T F h γ x) =
    TurmiteLean.Phase3.gammaVisit T F h γ x
```

</details>

<details>
<summary><code>single_visits_exhaust</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:186](../TurmiteLean/Phase3/GammaStar.lean#L186). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.single_visits_exhaust : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ) (v : TurmiteLean.Phase3.OldVisit F),
  v.val.cell.val = x.val.val →
    v = TurmiteLean.Phase3.gammaVisit T F h γ x ∨ v = TurmiteLean.Phase3.companionVisit T F h γ x
```

</details>

<details>
<summary><code>gamma_visit_unique</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:195](../TurmiteLean/Phase3/GammaStar.lean#L195). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.gamma_visit_unique : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ) (v : TurmiteLean.Phase3.OldVisit F),
  v.val.cell.val = x.val.val →
    TurmiteLean.Phase3.ownerOldVisit T F h v = γ → v = TurmiteLean.Phase3.gammaVisit T F h γ x
```

</details>

<details>
<summary><code>non_gamma_visit_unique</code></summary>

Source: [TurmiteLean/Phase3/GammaStar.lean:202](../TurmiteLean/Phase3/GammaStar.lean#L202). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.non_gamma_visit_unique : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ) (v : TurmiteLean.Phase3.OldVisit F),
  v.val.cell.val = x.val.val →
    TurmiteLean.Phase3.ownerOldVisit T F h v ≠ γ → v = TurmiteLean.Phase3.companionVisit T F h γ x
```

</details>

<details>
<summary><code>GammaStarExamples.single_cell_unique</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:14](../TurmiteLean/Phase3/GammaStarExamples.lean#L14). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_cell_unique : ∀ (x : TurmiteLean.GeometricExamples.single.CellIn),
  x = TurmiteLean.Phase3.InteractionBlocksExamples.singleCell
```

</details>

<details>
<summary><code>GammaStarExamples.single_blank_star</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:19](../TurmiteLean/Phase3/GammaStarExamples.lean#L19). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_blank_star : ∀ (i : Fin 2),
  TurmiteLean.Phase3.Star TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
    (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma i)
```

</details>

<details>
<summary><code>GammaStarExamples.single_blank_single</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:27](../TurmiteLean/Phase3/GammaStarExamples.lean#L27). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_blank_single : ∀ (i : Fin 2),
  TurmiteLean.Phase3.SinglePredicate TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
    (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma i) TurmiteLean.Phase3.InteractionBlocksExamples.singleCell
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_owner_equal</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:40](../TurmiteLean/Phase3/GammaStarExamples.lean#L40). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_owner_equal : TurmiteLean.Phase3.ownerOld
    TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
    TurmiteLean.GeometricExamples.shared_terminates
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
      TurmiteLean.GeometricExamples.shared_terminates 1) =
  TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_self</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:46](../TurmiteLean/Phase3/GammaStarExamples.lean#L46). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_self : ∀ (x : TurmiteLean.GeometricExamples.single.CellIn),
  TurmiteLean.Phase3.SelfPredicate TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
    TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma x
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_star</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:50](../TurmiteLean/Phase3/GammaStarExamples.lean#L50). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_star : TurmiteLean.Phase3.Star
  TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
  TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_distinct_gamma_arcs</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:53](../TurmiteLean/Phase3/GammaStarExamples.lean#L53). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_distinct_gamma_arcs : TurmiteLean.Phase3.oldVisitArc
      TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      (TurmiteLean.Phase2.SwitchExamples.singleEntry 0) ≠
    TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      (TurmiteLean.Phase2.SwitchExamples.singleEntry 1) ∧
  TurmiteLean.Phase3.ownerOldArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates
        (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)) =
      TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma ∧
    TurmiteLean.Phase3.ownerOldArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates
        (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)) =
      TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
```

</details>

<details>
<summary><code>GammaStarExamples.empty_no_marking</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:63](../TurmiteLean/Phase3/GammaStarExamples.lean#L63). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.empty_no_marking : ∀ (T : TurmiteLean.Configuration)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T TurmiteLean.GeometricExamples.empty ⋯), False
```

</details>

<details>
<summary><code>GammaStarExamples.c1_owner_iff</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:69](../TurmiteLean/Phase3/GammaStarExamples.lean#L69). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_owner_iff : ∀ (i : Fin 4),
  TurmiteLean.Phase3.ownerOld TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma ↔
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Parity i = 0
```

</details>

<details>
<summary><code>GammaStarExamples.c1_cell_cover</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:76](../TurmiteLean/Phase3/GammaStarExamples.lean#L76). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_cell_cover : ∀ (x : TurmiteLean.Phase3.InteractionBlocksExamples.c1F.CellIn),
  x = TurmiteLean.Phase3.InteractionBlocksExamples.c1X ∨ x = TurmiteLean.Phase3.InteractionBlocksExamples.c1Y
```

</details>

<details>
<summary><code>GammaStarExamples.c1_single</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:81](../TurmiteLean/Phase3/GammaStarExamples.lean#L81). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_single : ∀ (x : TurmiteLean.Phase3.InteractionBlocksExamples.c1F.CellIn),
  TurmiteLean.Phase3.SinglePredicate TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
    TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
    TurmiteLean.Phase3.GammaStarExamples.c1Gamma x
```

</details>

<details>
<summary><code>GammaStarExamples.c1_star</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:94](../TurmiteLean/Phase3/GammaStarExamples.lean#L94). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_star : TurmiteLean.Phase3.Star
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
  TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.GammaStarExamples.c1Gamma
```

</details>

<details>
<summary><code>GammaStarExamples.adj_old_colour_at</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:108](../TurmiteLean/Phase3/GammaStarExamples.lean#L108). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adj_old_colour_at : ∀ (i : Fin 4),
  TurmiteLean.Phase3.GammaStarExamples.adjOldColour (TurmiteLean.Phase2.SwitchExamples.adjInterval i) =
    TurmiteLean.Phase3.GammaStarExamples.adjOldLabel i
```

</details>

<details>
<summary><code>GammaStarExamples.adj_old_colour_successor</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:114](../TurmiteLean/Phase3/GammaStarExamples.lean#L114). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adj_old_colour_successor : ∀
  (J : TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯),
  TurmiteLean.Phase3.GammaStarExamples.adjOldColour
      (TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        TurmiteLean.GeometricExamples.blank J) =
    TurmiteLean.Phase3.GammaStarExamples.adjOldColour J
```

</details>

<details>
<summary><code>GammaStarExamples.adj_old_colour_power</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:121](../TurmiteLean/Phase3/GammaStarExamples.lean#L121). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adj_old_colour_power : ∀ (n : Nat)
  (J : TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯),
  TurmiteLean.Phase3.GammaStarExamples.adjOldColour
      (TurmiteLean.Phase2.currentIntervalPower TurmiteLean.GeometricExamples.blank
        TurmiteLean.GeometricExamples.adjacent ⋯ TurmiteLean.GeometricExamples.blank n J) =
    TurmiteLean.Phase3.GammaStarExamples.adjOldColour J
```

</details>

<details>
<summary><code>GammaStarExamples.adj_owner_colour</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:127](../TurmiteLean/Phase3/GammaStarExamples.lean#L127). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adj_owner_colour : ∀ (i j : Fin 4),
  TurmiteLean.Phase3.GammaStarExamples.adjacentGamma i = TurmiteLean.Phase3.GammaStarExamples.adjacentGamma j →
    TurmiteLean.Phase3.GammaStarExamples.adjOldLabel i = TurmiteLean.Phase3.GammaStarExamples.adjOldLabel j
```

</details>

<details>
<summary><code>GammaStarExamples.adjacent_zero_owner_three</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:134](../TurmiteLean/Phase3/GammaStarExamples.lean#L134). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adjacent_zero_owner_three : TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 3 =
  TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0
```

</details>

<details>
<summary><code>GammaStarExamples.adjacent_site_tables</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:139](../TurmiteLean/Phase3/GammaStarExamples.lean#L139). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adjacent_site_tables : TurmiteLean.Phase3.siteInterval
      TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.Phase2.SwitchExamples.adjX false =
    TurmiteLean.Phase2.SwitchExamples.adjInterval 0 ∧
  TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        TurmiteLean.Phase2.SwitchExamples.adjX true =
      TurmiteLean.Phase2.SwitchExamples.adjInterval 1 ∧
    TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
          TurmiteLean.Phase2.SwitchExamples.adjY false =
        TurmiteLean.Phase2.SwitchExamples.adjInterval 2 ∧
      TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
          TurmiteLean.Phase2.SwitchExamples.adjY true =
        TurmiteLean.Phase2.SwitchExamples.adjInterval 3
```

</details>

<details>
<summary><code>GammaStarExamples.adjacent_cell_cover</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:150](../TurmiteLean/Phase3/GammaStarExamples.lean#L150). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adjacent_cell_cover : ∀ (x : TurmiteLean.GeometricExamples.adjacent.CellIn),
  x = TurmiteLean.Phase2.SwitchExamples.adjX ∨ x = TurmiteLean.Phase2.SwitchExamples.adjY
```

</details>

<details>
<summary><code>GammaStarExamples.adjacent_star_positive</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:155](../TurmiteLean/Phase3/GammaStarExamples.lean#L155). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive : TurmiteLean.Phase3.Star
  TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
  (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
```

</details>

<details>
<summary><code>GammaStarExamples.adjacent_single_positive</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:161](../TurmiteLean/Phase3/GammaStarExamples.lean#L161). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adjacent_single_positive : ∀ (x : TurmiteLean.GeometricExamples.adjacent.CellIn),
  TurmiteLean.Phase3.SinglePredicate TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) x
```

</details>

<details>
<summary><code>GammaStarExamples.adjacent_star_negative</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:168](../TurmiteLean/Phase3/GammaStarExamples.lean#L168). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adjacent_star_negative : ¬TurmiteLean.Phase3.Star
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 1)
```

</details>

<details>
<summary><code>GammaStarExamples.c1_no_self</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:174](../TurmiteLean/Phase3/GammaStarExamples.lean#L174). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_no_self : ∀ (x : TurmiteLean.Phase3.InteractionBlocksExamples.c1F.CellIn),
  ¬TurmiteLean.Phase3.SelfPredicate TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma x
```

</details>

<details>
<summary><code>GammaStarExamples.c1_self_selection_empty</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:177](../TurmiteLean/Phase3/GammaStarExamples.lean#L177). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_self_selection_empty : (TurmiteLean.Phase3.selfSelection
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
      TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.GammaStarExamples.c1Gamma).sites =
  []
```

</details>

<details>
<summary><code>GammaStarExamples.c1_self_configuration_old</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:180](../TurmiteLean/Phase3/GammaStarExamples.lean#L180). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_self_configuration_old : TurmiteLean.Phase3.selfConfiguration
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
    TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.GammaStarExamples.c1Gamma =
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
```

</details>

<details>
<summary><code>GammaStarExamples.c1_one_gamma_piece</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:183](../TurmiteLean/Phase3/GammaStarExamples.lean#L183). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_one_gamma_piece : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.GammaPiece TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
    TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
    TurmiteLean.Phase3.GammaStarExamples.c1Gamma)
  1
```

</details>

<details>
<summary><code>GammaStarExamples.adjacent_one_gamma_piece</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:186](../TurmiteLean/Phase3/GammaStarExamples.lean#L186). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adjacent_one_gamma_piece : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.GammaPiece TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0))
  1
```

</details>

<details>
<summary><code>GammaStarExamples.all_f_cells_single</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:189](../TurmiteLean/Phase3/GammaStarExamples.lean#L189). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.all_f_cells_single : TurmiteLean.Phase3.allFCells
    TurmiteLean.GeometricExamples.single =
  [TurmiteLean.Phase3.InteractionBlocksExamples.singleCell]
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_selection</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:191](../TurmiteLean/Phase3/GammaStarExamples.lean#L191). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_selection : (TurmiteLean.Phase3.selfSelection
      TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma).sites =
  [TurmiteLean.Phase3.InteractionBlocksExamples.singleCell]
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_self_configuration</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:195](../TurmiteLean/Phase3/GammaStarExamples.lean#L195). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_self_configuration : TurmiteLean.Phase3.selfConfiguration
    TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
    TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma =
  TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_gamma_all</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:201](../TurmiteLean/Phase3/GammaStarExamples.lean#L201). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_gamma_all : ∀
  (J :
    TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates),
  TurmiteLean.Phase3.ownerOld TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates J =
    TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_no_companion</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:209](../TurmiteLean/Phase3/GammaStarExamples.lean#L209). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_no_companion : ∀
  (K :
    TurmiteLean.Phase3.Companion TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma),
  False
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_self_fixed</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:213](../TurmiteLean/Phase3/GammaStarExamples.lean#L213). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_self_fixed : ∀
  (J :
    TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates
      (TurmiteLean.Phase3.selfConfiguration TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma)
      J =
    J
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_self_power_fixed</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:219](../TurmiteLean/Phase3/GammaStarExamples.lean#L219). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_self_power_fixed : ∀ (n : Nat)
  (J :
    TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates),
  TurmiteLean.Phase2.currentIntervalPower TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates
      (TurmiteLean.Phase3.selfConfiguration TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma)
      n J =
    J
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_piece_relation</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:225](../TurmiteLean/Phase3/GammaStarExamples.lean#L225). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_piece_relation : ∀
  (J K :
    TurmiteLean.Phase3.GammaInterval TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma),
  TurmiteLean.Phase3.GammaPieceOrbit TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma J K ↔
    J = K
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_label_at</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:241](../TurmiteLean/Phase3/GammaStarExamples.lean#L241). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_label_at : ∀ (i : Fin 2),
  TurmiteLean.Phase3.GammaStarExamples.singleSharedLabel
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i) =
    i
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_piece_label_injective</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:252](../TurmiteLean/Phase3/GammaStarExamples.lean#L252). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
@TurmiteLean.Phase3.GammaStarExamples.single_shared_piece_label_injective : ∀
  {P Q :
    TurmiteLean.Phase3.GammaPiece TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma},
  TurmiteLean.Phase3.GammaStarExamples.singleSharedPieceLabel P =
      TurmiteLean.Phase3.GammaStarExamples.singleSharedPieceLabel Q →
    P = Q
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_piece_label_surjective</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:265](../TurmiteLean/Phase3/GammaStarExamples.lean#L265). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_piece_label_surjective : ∀ (i : Fin 2),
  ∃ P, TurmiteLean.Phase3.GammaStarExamples.singleSharedPieceLabel P = i
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_two_gamma_pieces</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:268](../TurmiteLean/Phase3/GammaStarExamples.lean#L268). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_two_gamma_pieces : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.GammaPiece TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
    TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma)
  2
```

</details>

<details>
<summary><code>GammaStarExamples.c1_single_visits</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:278](../TurmiteLean/Phase3/GammaStarExamples.lean#L278). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_single_visits : TurmiteLean.Phase3.gammaVisit
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
      TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.GammaStarExamples.c1Gamma
      TurmiteLean.Phase3.GammaStarExamples.c1SingleX =
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry 0 ∧
  TurmiteLean.Phase3.companionVisit TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleX =
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry 1 ∧
    TurmiteLean.Phase3.gammaVisit TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleY =
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry 2 ∧
      TurmiteLean.Phase3.companionVisit TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleY =
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry 3
```

</details>

<details>
<summary><code>GammaStarExamples.c1_companion_sites</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:300](../TurmiteLean/Phase3/GammaStarExamples.lean#L300). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_companion_sites : TurmiteLean.Phase3.companionOf
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
      TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.GammaStarExamples.c1Gamma
      TurmiteLean.Phase3.GammaStarExamples.c1SingleX =
    TurmiteLean.Phase3.GammaStarExamples.c1Companion ∧
  TurmiteLean.Phase3.companionOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleY =
    TurmiteLean.Phase3.GammaStarExamples.c1Companion
```

</details>

<details>
<summary><code>GammaStarExamples.c1_old_outgoing_one</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:318](../TurmiteLean/Phase3/GammaStarExamples.lean#L318). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_old_outgoing_one : TurmiteLean.Phase3.outgoingOld
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
    TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
    (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry 1) =
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval 3
```

</details>

<details>
<summary><code>GammaStarExamples.c1_old_outgoing_three</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:321](../TurmiteLean/Phase3/GammaStarExamples.lean#L321). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_old_outgoing_three : TurmiteLean.Phase3.outgoingOld
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
    TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
    (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry 3) =
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval 1
```

</details>

<details>
<summary><code>GammaStarExamples.c1_site_rotation</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:324](../TurmiteLean/Phase3/GammaStarExamples.lean#L324). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_site_rotation : (TurmiteLean.Phase3.companionSiteRotation
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
          TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.GammaStarExamples.c1Gamma
          TurmiteLean.Phase3.GammaStarExamples.c1_star TurmiteLean.Phase3.GammaStarExamples.c1Companion).toFun
      TurmiteLean.Phase3.GammaStarExamples.c1CompanionSiteX =
    TurmiteLean.Phase3.GammaStarExamples.c1CompanionSiteY ∧
  (TurmiteLean.Phase3.companionSiteRotation TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star
          TurmiteLean.Phase3.GammaStarExamples.c1Companion).toFun
      TurmiteLean.Phase3.GammaStarExamples.c1CompanionSiteY =
    TurmiteLean.Phase3.GammaStarExamples.c1CompanionSiteX
```

</details>

<details>
<summary><code>GammaStarExamples.c1_same_site_flanks</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:347](../TurmiteLean/Phase3/GammaStarExamples.lean#L347). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_same_site_flanks : TurmiteLean.Phase3.pieceOf
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
      TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.GammaStarExamples.c1Gamma
      (TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleX) =
    TurmiteLean.Phase3.pieceOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma
      (TurmiteLean.Phase3.gammaOutgoing TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleX) ∧
  TurmiteLean.Phase3.pieceOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma
      (TurmiteLean.Phase3.gammaIncoming TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleY) =
    TurmiteLean.Phase3.pieceOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.GammaStarExamples.c1Gamma
      (TurmiteLean.Phase3.gammaOutgoing TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1SingleY)
```

</details>

<details>
<summary><code>GammaStarExamples.single_companion_site_unique</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:363](../TurmiteLean/Phase3/GammaStarExamples.lean#L363). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_companion_site_unique : ∀
  (x :
    TurmiteLean.Phase3.CompanionSite TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0)
      TurmiteLean.Phase3.GammaStarExamples.singleBlankCompanion),
  x = TurmiteLean.Phase3.GammaStarExamples.singleBlankCompanionSite
```

</details>

<details>
<summary><code>GammaStarExamples.single_site_rotation_fixed</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:369](../TurmiteLean/Phase3/GammaStarExamples.lean#L369). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_site_rotation_fixed : (TurmiteLean.Phase3.companionSiteRotation
        TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) ⋯
        TurmiteLean.Phase3.GammaStarExamples.singleBlankCompanion).toFun
    TurmiteLean.Phase3.GammaStarExamples.singleBlankCompanionSite =
  TurmiteLean.Phase3.GammaStarExamples.singleBlankCompanionSite
```

</details>

<details>
<summary><code>GammaStarExamples.adjacent_empty_same_site</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:377](../TurmiteLean/Phase3/GammaStarExamples.lean#L377). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adjacent_empty_same_site : TurmiteLean.SegmentExtraction.FirstReturn
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
    (TurmiteLean.Phase2.SwitchExamples.adjEntry 3).val TurmiteLean.GeometricExamples.adjacentEast 0 ∧
  (TurmiteLean.Phase3.gammaIncoming TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
          (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
          TurmiteLean.Phase3.GammaStarExamples.adjacentSingleY).val =
      TurmiteLean.Phase2.SwitchExamples.adjInterval 3 ∧
    (TurmiteLean.Phase3.gammaOutgoing TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
            (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
            TurmiteLean.Phase3.GammaStarExamples.adjacentSingleY).val =
        TurmiteLean.Phase2.SwitchExamples.adjInterval 0 ∧
      TurmiteLean.Phase3.sitePiece TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
          (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) TurmiteLean.Phase3.GammaStarExamples.adjacentSingleY =
        TurmiteLean.Phase3.pieceOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
          (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
          (TurmiteLean.Phase3.gammaOutgoing TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
            (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) TurmiteLean.Phase3.GammaStarExamples.adjacentSingleY)
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_two_piece_components</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:399](../TurmiteLean/Phase3/GammaStarExamples.lean#L399). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_two_piece_components : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.PieceComponent TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
    TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma)
  2
```

</details>

<details>
<summary><code>GammaStarExamples.c1_one_piece_component</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:403](../TurmiteLean/Phase3/GammaStarExamples.lean#L403). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_one_piece_component : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.PieceComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
    TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
    TurmiteLean.Phase3.GammaStarExamples.c1Gamma)
  1
```

</details>

<details>
<summary><code>GammaStarExamples.c1_repeated_companion_darts</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:406](../TurmiteLean/Phase3/GammaStarExamples.lean#L406). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_repeated_companion_darts : ⟨TurmiteLean.Phase3.GammaStarExamples.c1Companion,
      TurmiteLean.Phase3.GammaStarExamples.c1CompanionSiteX⟩ ≠
    ⟨TurmiteLean.Phase3.GammaStarExamples.c1Companion, TurmiteLean.Phase3.GammaStarExamples.c1CompanionSiteY⟩ ∧
  TurmiteLean.Phase3.pieceVertexOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma
        ⟨TurmiteLean.Phase3.GammaStarExamples.c1Companion, TurmiteLean.Phase3.GammaStarExamples.c1CompanionSiteX⟩ =
      TurmiteLean.Phase3.pieceVertexOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma
        ⟨TurmiteLean.Phase3.GammaStarExamples.c1Companion, TurmiteLean.Phase3.GammaStarExamples.c1CompanionSiteY⟩ ∧
    TurmiteLean.Phase3.companionEdgeOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma
        ⟨TurmiteLean.Phase3.GammaStarExamples.c1Companion, TurmiteLean.Phase3.GammaStarExamples.c1CompanionSiteX⟩ =
      TurmiteLean.Phase3.companionEdgeOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma
        ⟨TurmiteLean.Phase3.GammaStarExamples.c1Companion, TurmiteLean.Phase3.GammaStarExamples.c1CompanionSiteY⟩
```

</details>

<details>
<summary><code>GammaStarExamples.single_unary_attachment</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:418](../TurmiteLean/Phase3/GammaStarExamples.lean#L418). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_unary_attachment : TurmiteLean.Phase3.PieceIncidence
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
    (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0)
    (TurmiteLean.Phase3.sitePiece TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) TurmiteLean.Phase3.GammaStarExamples.singleBlankSite)
    TurmiteLean.Phase3.GammaStarExamples.singleBlankCompanion ∧
  ∀
    (P :
      TurmiteLean.Phase3.PieceVertex TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0)),
    TurmiteLean.Phase3.PieceIncidence TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) P
        TurmiteLean.Phase3.GammaStarExamples.singleBlankCompanion →
      P =
        TurmiteLean.Phase3.sitePiece TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
          (TurmiteLean.Phase3.GammaStarExamples.singleBlankGamma 0) TurmiteLean.Phase3.GammaStarExamples.singleBlankSite
```

</details>

<details>
<summary><code>GammaStarExamples.adjacent_companion_labels</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:439](../TurmiteLean/Phase3/GammaStarExamples.lean#L439). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adjacent_companion_labels : TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionX.val =
    TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 1 ∧
  TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionY.val = TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 2
```

</details>

<details>
<summary><code>GammaStarExamples.adjacent_distinct_identical_hyperedges</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:452](../TurmiteLean/Phase3/GammaStarExamples.lean#L452). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.adjacent_distinct_identical_hyperedges : TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionX ≠
    TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionY ∧
  ∀
    (P :
      TurmiteLean.Phase3.GammaPiece TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)),
    TurmiteLean.Phase3.PieceIncidence TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) P
        TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionX ↔
      TurmiteLean.Phase3.PieceIncidence TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) P TurmiteLean.Phase3.GammaStarExamples.adjacentCompanionY
```

</details>

<details>
<summary><code>GammaStarExamples.c1_all_selection_configuration</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:466](../TurmiteLean/Phase3/GammaStarExamples.lean#L466). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_all_selection_configuration : TurmiteLean.Phase3.selectedConfiguration
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection =
  TurmiteLean.Phase3.InteractionBlocksExamples.c1F.switchConfiguration
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
```

</details>

<details>
<summary><code>GammaStarExamples.c1_final_classification</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:482](../TurmiteLean/Phase3/GammaStarExamples.lean#L482). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_final_classification : ∀ (i j : Fin 4),
  TurmiteLean.Phase2.CurrentIntervalOrbit TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.switchConfiguration
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Old)
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i)
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval j) ↔
    TurmiteLean.Phase3.InteractionBlocksExamples.c1FinalLabel i =
      TurmiteLean.Phase3.InteractionBlocksExamples.c1FinalLabel j
```

</details>

<details>
<summary><code>GammaStarExamples.c1_one_component_two_final_curves</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:488](../TurmiteLean/Phase3/GammaStarExamples.lean#L488). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_one_component_two_final_curves : TurmiteLean.Phase3.Star
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
    TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.GammaStarExamples.c1Gamma ∧
  TurmiteLean.HasCardinality
      (TurmiteLean.Phase3.PieceComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma)
      1 ∧
    TurmiteLean.HasCardinality
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.AffectedComponents
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.switchConfiguration
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Old))
      2
```

</details>

<details>
<summary><code>GammaStarExamples.c1_final_to_piece_not_injective</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:496](../TurmiteLean/Phase3/GammaStarExamples.lean#L496). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_final_to_piece_not_injective : ∃ O P,
  O ≠ P ∧
    TurmiteLean.Phase3.finalToPieceComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star O =
      TurmiteLean.Phase3.finalToPieceComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star P
```

</details>

<details>
<summary><code>GammaStarExamples.c1_affected_to_piece_not_injective</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:511](../TurmiteLean/Phase3/GammaStarExamples.lean#L511). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.c1_affected_to_piece_not_injective : ∃ A B,
  A ≠ B ∧
    TurmiteLean.Phase3.affectedCurveToPieceComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star A =
      TurmiteLean.Phase3.affectedCurveToPieceComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.GammaStarExamples.c1Gamma TurmiteLean.Phase3.GammaStarExamples.c1_star B
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_isolated</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:523](../TurmiteLean/Phase3/GammaStarExamples.lean#L523). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_isolated : ∀
  (P :
    TurmiteLean.Phase3.GammaPiece TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma)
  (x :
    TurmiteLean.Phase3.SingleSite TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma),
  TurmiteLean.Phase3.sitePiece TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma x ≠
    P
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_isolated_final_orbit</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:527](../TurmiteLean/Phase3/GammaStarExamples.lean#L527). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_isolated_final_orbit : ∀
  (P :
    TurmiteLean.Phase3.GammaPiece TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma),
  ∃ O,
    ∀
      (J :
        TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          TurmiteLean.GeometricExamples.shared_terminates),
      TurmiteLean.Phase2.currentIntervalOrbitClass TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
            (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld) J =
          O ↔
        TurmiteLean.Phase2.currentIntervalOrbitClass TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
            (TurmiteLean.Phase3.selfConfiguration TurmiteLean.GeometricExamples.sharedOld
              TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
              TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma)
            J =
          TurmiteLean.Phase3.gammaPieceInSelf TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
            TurmiteLean.Phase3.GammaStarExamples.singleSharedGamma P
```

</details>

<details>
<summary><code>GammaStarExamples.single_shared_different_curves_same_cell</code></summary>

Source: [TurmiteLean/Phase3/GammaStarExamples.lean:535](../TurmiteLean/Phase3/GammaStarExamples.lean#L535). D5b.4b G1. Supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope; MECHANISM lines 17880–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h, supplied γ; STAR only where explicitly quantified. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.GammaStarExamples.single_shared_different_curves_same_cell : (TurmiteLean.GeometricExamples.single.switchConfiguration
          TurmiteLean.GeometricExamples.sharedOld).curveComponent
      (TurmiteLean.GeometricExamples.single.global (TurmiteLean.Phase2.SwitchExamples.singleEntry 0).val) ≠
    (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld).curveComponent
      (TurmiteLean.GeometricExamples.single.global (TurmiteLean.Phase2.SwitchExamples.singleEntry 1).val) ∧
  (TurmiteLean.Phase2.SwitchExamples.singleEntry 0).val.cell =
    (TurmiteLean.Phase2.SwitchExamples.singleEntry 1).val.cell
```

</details>

<details>
<summary><code>site_intervals_distinct</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:19](../TurmiteLean/Phase3/InteractionBlocks.lean#L19). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_intervals_distinct : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  TurmiteLean.Phase3.siteInterval T F h x false ≠ TurmiteLean.Phase3.siteInterval T F h x true
```

</details>

<details>
<summary><code>site_darts_distinct</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:35](../TurmiteLean/Phase3/InteractionBlocks.lean#L35). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_darts_distinct : ∀ (F : TurmiteLean.ExchangedCells) (A : TurmiteLean.Phase3.SiteSelection F)
  (x : TurmiteLean.Phase3.SelectedSite A), (x, false) ≠ (x, true)
```

</details>

<details>
<summary><code>site_adjacent_symm</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:46](../TurmiteLean/Phase3/InteractionBlocks.lean#L46). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_adjacent_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) {O P : TurmiteLean.Phase3.InteractionVertex T F h U},
  TurmiteLean.Phase3.SiteAdjacent T F h U A O P → TurmiteLean.Phase3.SiteAdjacent T F h U A P O
```

</details>

<details>
<summary><code>site_connected_refl</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:55](../TurmiteLean/Phase3/InteractionBlocks.lean#L55). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_connected_refl : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (O : TurmiteLean.Phase3.InteractionVertex T F h U),
  TurmiteLean.Phase3.SiteConnected T F h U A O O
```

</details>

<details>
<summary><code>site_connected_trans</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:57](../TurmiteLean/Phase3/InteractionBlocks.lean#L57). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_connected_trans : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) {O P Q : TurmiteLean.Phase3.InteractionVertex T F h U},
  TurmiteLean.Phase3.SiteConnected T F h U A O P →
    TurmiteLean.Phase3.SiteConnected T F h U A P Q → TurmiteLean.Phase3.SiteConnected T F h U A O Q
```

</details>

<details>
<summary><code>site_connected_symm</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:64](../TurmiteLean/Phase3/InteractionBlocks.lean#L64). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_connected_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) {O P : TurmiteLean.Phase3.InteractionVertex T F h U},
  TurmiteLean.Phase3.SiteConnected T F h U A O P → TurmiteLean.Phase3.SiteConnected T F h U A P O
```

</details>

<details>
<summary><code>interaction_component_eq_iff</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:83](../TurmiteLean/Phase3/InteractionBlocks.lean#L83). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_component_eq_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (O P : TurmiteLean.Phase3.InteractionVertex T F h U),
  TurmiteLean.Phase3.interactionComponent T F h U A O = TurmiteLean.Phase3.interactionComponent T F h U A P ↔
    TurmiteLean.Phase3.SiteConnected T F h U A O P
```

</details>

<details>
<summary><code>block_eq_iff</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:87](../TurmiteLean/Phase3/InteractionBlocks.lean#L87). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.block_eq_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J K : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A J = TurmiteLean.Phase3.blockOf T F h U A K ↔
    TurmiteLean.Phase3.SiteConnected T F h U A (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J)
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U K)
```

</details>

<details>
<summary><code>interaction_block_representative</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:91](../TurmiteLean/Phase3/InteractionBlocks.lean#L91). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_block_representative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A),
  ∃ J, TurmiteLean.Phase3.blockOf T F h U A J = κ
```

</details>

<details>
<summary><code>site_factor_first</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:98](../TurmiteLean/Phase3/InteractionBlocks.lean#L98). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_factor_first : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  TurmiteLean.Phase2.intervalEndSwitch T F h x (TurmiteLean.Phase3.siteInterval T F h x false) =
    TurmiteLean.Phase3.siteInterval T F h x true
```

</details>

<details>
<summary><code>site_factor_second</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:109](../TurmiteLean/Phase3/InteractionBlocks.lean#L109). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_factor_second : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  TurmiteLean.Phase2.intervalEndSwitch T F h x (TurmiteLean.Phase3.siteInterval T F h x true) =
    TurmiteLean.Phase3.siteInterval T F h x false
```

</details>

<details>
<summary><code>site_factor_support</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:113](../TurmiteLean/Phase3/InteractionBlocks.lean#L113). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_factor_support : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalEndSwitch T F h x J ≠ J ↔
    J = TurmiteLean.Phase3.siteInterval T F h x false ∨ J = TurmiteLean.Phase3.siteInterval T F h x true
```

</details>

<details>
<summary><code>interaction_base_invariant</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:126](../TurmiteLean/Phase3/InteractionBlocks.lean#L126). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_base_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A (TurmiteLean.Phase2.currentSuccessor T F h U J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

</details>

<details>
<summary><code>interaction_base_inverse_invariant</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:132](../TurmiteLean/Phase3/InteractionBlocks.lean#L132). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_base_inverse_invariant : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A (TurmiteLean.Phase2.currentPredecessor T F h U J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

</details>

<details>
<summary><code>interaction_factor_invariant</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:138](../TurmiteLean/Phase3/InteractionBlocks.lean#L138). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_factor_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (x : TurmiteLean.Phase3.SelectedSite A)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A (TurmiteLean.Phase2.intervalEndSwitch T F h x.val J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

</details>

<details>
<summary><code>interaction_factor_inverse_invariant</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:149](../TurmiteLean/Phase3/InteractionBlocks.lean#L149). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_factor_inverse_invariant : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (x : TurmiteLean.Phase3.SelectedSite A)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A ((TurmiteLean.Phase2.intervalEndSwitchBijection T F h x.val).invFun J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

</details>

<details>
<summary><code>end_switch_at_selected_cell</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:162](../TurmiteLean/Phase3/InteractionBlocks.lean#L162). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.end_switch_at_selected_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.endSwitchAt T F h x.val J = TurmiteLean.Phase2.intervalEndSwitch T F h x J
```

</details>

<details>
<summary><code>selected_successor_factorisation</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:167](../TurmiteLean/Phase3/InteractionBlocks.lean#L167). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.selected_successor_factorisation : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (xs : List F.CellIn)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.toggleSites U xs) J =
    TurmiteLean.Phase2.currentSuccessor T F h U (TurmiteLean.Phase2.endSwitchProduct T F h (List.map Subtype.val xs) J)
```

</details>

<details>
<summary><code>interaction_product_invariant</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:178](../TurmiteLean/Phase3/InteractionBlocks.lean#L178). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_product_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (xs : List F.CellIn),
  (∀ (x : F.CellIn), x ∈ xs → x ∈ A.sites) →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.blockOf T F h U A (TurmiteLean.Phase2.endSwitchProduct T F h (List.map Subtype.val xs) J) =
        TurmiteLean.Phase3.blockOf T F h U A J
```

</details>

<details>
<summary><code>interaction_final_invariant</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:189](../TurmiteLean/Phase3/InteractionBlocks.lean#L189). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_final_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A
      (TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selectedConfiguration U A) J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

</details>

<details>
<summary><code>interaction_inverse_invariant</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:194](../TurmiteLean/Phase3/InteractionBlocks.lean#L194). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_inverse_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A
      (TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.Phase3.selectedConfiguration U A) J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

</details>

<details>
<summary><code>interaction_power_invariant</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:200](../TurmiteLean/Phase3/InteractionBlocks.lean#L200). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_power_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (n : Nat) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A
      (TurmiteLean.Phase2.currentIntervalPower T F h (TurmiteLean.Phase3.selectedConfiguration U A) n J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

</details>

<details>
<summary><code>interaction_native_containment</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:206](../TurmiteLean/Phase3/InteractionBlocks.lean#L206). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_native_containment : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) {J K : TurmiteLean.Phase2.Interval T F h},
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selectedConfiguration U A) J K →
    TurmiteLean.Phase3.blockOf T F h U A J = TurmiteLean.Phase3.blockOf T F h U A K
```

</details>

<details>
<summary><code>site_adjacent_perm</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:213](../TurmiteLean/Phase3/InteractionBlocks.lean#L213). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_adjacent_perm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    ∀ (O P : TurmiteLean.Phase3.InteractionVertex T F h U),
      TurmiteLean.Phase3.SiteAdjacent T F h U A O P ↔ TurmiteLean.Phase3.SiteAdjacent T F h U B O P
```

</details>

<details>
<summary><code>site_connected_of_perm</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:221](../TurmiteLean/Phase3/InteractionBlocks.lean#L221). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_connected_of_perm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    ∀ {O P : TurmiteLean.Phase3.InteractionVertex T F h U},
      TurmiteLean.Phase3.SiteConnected T F h U A O P → TurmiteLean.Phase3.SiteConnected T F h U B O P
```

</details>

<details>
<summary><code>interaction_blocks_order_independent</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:227](../TurmiteLean/Phase3/InteractionBlocks.lean#L227). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_blocks_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    ∀ (J K : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.blockOf T F h U A J = TurmiteLean.Phase3.blockOf T F h U A K ↔
        TurmiteLean.Phase3.blockOf T F h U B J = TurmiteLean.Phase3.blockOf T F h U B K
```

</details>

<details>
<summary><code>selected_permutation_order_independent</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:233](../TurmiteLean/Phase3/InteractionBlocks.lean#L233). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.selected_permutation_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selectedConfiguration U A) J =
        TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selectedConfiguration U B) J
```

</details>

<details>
<summary><code>selected_inverse_order_independent</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:239](../TurmiteLean/Phase3/InteractionBlocks.lean#L239). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.selected_inverse_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.Phase3.selectedConfiguration U A) J =
        TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.Phase3.selectedConfiguration U B) J
```

</details>

<details>
<summary><code>selected_bijection_order_independent</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:246](../TurmiteLean/Phase3/InteractionBlocks.lean#L246). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.selected_bijection_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    TurmiteLean.Phase2.currentSegmentPermutation T F h (TurmiteLean.Phase3.selectedConfiguration U A) =
      TurmiteLean.Phase2.currentSegmentPermutation T F h (TurmiteLean.Phase3.selectedConfiguration U B)
```

</details>

<details>
<summary><code>native_to_interaction_class</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:255](../TurmiteLean/Phase3/InteractionBlocks.lean#L255). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.native_to_interaction_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.nativeToInteraction T F h U A
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selectedConfiguration U A) J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

</details>

<details>
<summary><code>native_to_interaction_surjective</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:259](../TurmiteLean/Phase3/InteractionBlocks.lean#L259). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.native_to_interaction_surjective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A),
  ∃ O, TurmiteLean.Phase3.nativeToInteraction T F h U A O = κ
```

</details>

<details>
<summary><code>interaction_restriction_left_inv</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:276](../TurmiteLean/Phase3/InteractionBlocks.lean#L276). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_restriction_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A)
  (J : TurmiteLean.Phase3.InteractionFibre T F h U A κ),
  (TurmiteLean.Phase3.interactionRestriction T F h U A κ).invFun
      ((TurmiteLean.Phase3.interactionRestriction T F h U A κ).toFun J) =
    J
```

</details>

<details>
<summary><code>interaction_restriction_right_inv</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:281](../TurmiteLean/Phase3/InteractionBlocks.lean#L281). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_restriction_right_inv : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A)
  (J : TurmiteLean.Phase3.InteractionFibre T F h U A κ),
  (TurmiteLean.Phase3.interactionRestriction T F h U A κ).toFun
      ((TurmiteLean.Phase3.interactionRestriction T F h U A κ).invFun J) =
    J
```

</details>

<details>
<summary><code>restricted_power_val</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:292](../TurmiteLean/Phase3/InteractionBlocks.lean#L292). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.restricted_power_val : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A) (n : Nat)
  (J : TurmiteLean.Phase3.InteractionFibre T F h U A κ),
  (TurmiteLean.Phase3.restrictedPower T F h U A κ n J).val =
    TurmiteLean.Phase2.currentIntervalPower T F h (TurmiteLean.Phase3.selectedConfiguration U A) n J.val
```

</details>

<details>
<summary><code>restricted_orbit_iff_native</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:305](../TurmiteLean/Phase3/InteractionBlocks.lean#L305). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.restricted_orbit_iff_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A)
  (J K : TurmiteLean.Phase3.InteractionFibre T F h U A κ),
  TurmiteLean.Phase3.RestrictedOrbit T F h U A κ J K ↔
    TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selectedConfiguration U A) J.val K.val
```

</details>

<details>
<summary><code>interaction_orbit_rep_at</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:338](../TurmiteLean/Phase3/InteractionBlocks.lean#L338). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_orbit_rep_at : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A)
  (J : TurmiteLean.Phase2.Interval T F h) (member : TurmiteLean.Phase3.blockOf T F h U A J = κ),
  ⟨κ, TurmiteLean.Phase3.restrictedOrbitClass T F h U A κ ⟨J, member⟩⟩ =
    TurmiteLean.Phase3.interactionOrbitRepresentative T F h U A J
```

</details>

<details>
<summary><code>interaction_orbit_rep_well_defined</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:345](../TurmiteLean/Phase3/InteractionBlocks.lean#L345). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_orbit_rep_well_defined : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) {J K : TurmiteLean.Phase2.Interval T F h},
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selectedConfiguration U A) J K →
    TurmiteLean.Phase3.interactionOrbitRepresentative T F h U A J =
      TurmiteLean.Phase3.interactionOrbitRepresentative T F h U A K
```

</details>

<details>
<summary><code>interaction_decomposition_left_inv</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:368](../TurmiteLean/Phase3/InteractionBlocks.lean#L368). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_decomposition_left_inv : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F)
  (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (TurmiteLean.Phase3.selectedConfiguration U A)),
  TurmiteLean.Phase3.interactionOrbitReassemble T F h U A (TurmiteLean.Phase3.interactionOrbitDecompose T F h U A O) = O
```

</details>

<details>
<summary><code>interaction_decomposition_right_inv</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:373](../TurmiteLean/Phase3/InteractionBlocks.lean#L373). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_decomposition_right_inv : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (S : TurmiteLean.Phase3.InteractionOrbitSum T F h U A),
  TurmiteLean.Phase3.interactionOrbitDecompose T F h U A (TurmiteLean.Phase3.interactionOrbitReassemble T F h U A S) = S
```

</details>

<details>
<summary><code>interaction_decomposition_representative</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:388](../TurmiteLean/Phase3/InteractionBlocks.lean#L388). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_decomposition_representative : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  (TurmiteLean.Phase3.interactionOrbitDecomposition T F h U A).toFun
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selectedConfiguration U A) J) =
    TurmiteLean.Phase3.interactionOrbitRepresentative T F h U A J
```

</details>

<details>
<summary><code>invariant_relation_base_power</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:392](../TurmiteLean/Phase3/InteractionBlocks.lean#L392). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.invariant_relation_base_power : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (ρ : Setoid (TurmiteLean.Phase2.Interval T F h)),
  (∀ (J : TurmiteLean.Phase2.Interval T F h), Setoid.r J (TurmiteLean.Phase2.currentSuccessor T F h U J)) →
    ∀ (n : Nat) (J : TurmiteLean.Phase2.Interval T F h),
      Setoid.r J (TurmiteLean.Phase2.currentIntervalPower T F h U n J)
```

</details>

<details>
<summary><code>invariant_relation_base_native</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:399](../TurmiteLean/Phase3/InteractionBlocks.lean#L399). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.invariant_relation_base_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (ρ : Setoid (TurmiteLean.Phase2.Interval T F h)),
  (∀ (J : TurmiteLean.Phase2.Interval T F h), Setoid.r J (TurmiteLean.Phase2.currentSuccessor T F h U J)) →
    ∀ {J K : TurmiteLean.Phase2.Interval T F h}, TurmiteLean.Phase2.CurrentIntervalOrbit T F h U J K → Setoid.r J K
```

</details>

<details>
<summary><code>interaction_connected_least</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:409](../TurmiteLean/Phase3/InteractionBlocks.lean#L409). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_connected_least : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (ρ : Setoid (TurmiteLean.Phase2.Interval T F h)),
  (∀ (J : TurmiteLean.Phase2.Interval T F h), Setoid.r J (TurmiteLean.Phase2.currentSuccessor T F h U J)) →
    (∀ (x : TurmiteLean.Phase3.SelectedSite A) (J : TurmiteLean.Phase2.Interval T F h),
        Setoid.r J (TurmiteLean.Phase2.intervalEndSwitch T F h x.val J)) →
      ∀ (J K : TurmiteLean.Phase2.Interval T F h),
        TurmiteLean.Phase3.SiteConnected T F h U A (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J)
            (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U K) →
          Setoid.r J K
```

</details>

<details>
<summary><code>interaction_finest_common_invariant</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:441](../TurmiteLean/Phase3/InteractionBlocks.lean#L441). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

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

</details>

<details>
<summary><code>interaction_invariant_partition_iff</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:447](../TurmiteLean/Phase3/InteractionBlocks.lean#L447). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_invariant_partition_iff : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (ρ : Setoid (TurmiteLean.Phase2.Interval T F h)),
  ((∀ (J : TurmiteLean.Phase2.Interval T F h), Setoid.r J (TurmiteLean.Phase2.currentSuccessor T F h U J)) ∧
      ∀ (x : TurmiteLean.Phase3.SelectedSite A) (J : TurmiteLean.Phase2.Interval T F h),
        Setoid.r J (TurmiteLean.Phase2.intervalEndSwitch T F h x.val J)) ↔
    ∀ (J K : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.blockOf T F h U A J = TurmiteLean.Phase3.blockOf T F h U A K → Setoid.r J K
```

</details>

<details>
<summary><code>invariant_relation_from_endpoint_pairs</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:458](../TurmiteLean/Phase3/InteractionBlocks.lean#L458). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.invariant_relation_from_endpoint_pairs : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (A : TurmiteLean.Phase3.SiteSelection F) (ρ : Setoid (TurmiteLean.Phase2.Interval T F h)),
  (∀ (x : TurmiteLean.Phase3.SelectedSite A),
      Setoid.r (TurmiteLean.Phase3.siteInterval T F h x.val false) (TurmiteLean.Phase3.siteInterval T F h x.val true)) →
    ∀ (x : TurmiteLean.Phase3.SelectedSite A) (J : TurmiteLean.Phase2.Interval T F h),
      Setoid.r J (TurmiteLean.Phase2.intervalEndSwitch T F h x.val J)
```

</details>

<details>
<summary><code>interaction_least_generated_relation</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:470](../TurmiteLean/Phase3/InteractionBlocks.lean#L470). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.interaction_least_generated_relation : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (ρ : Setoid (TurmiteLean.Phase2.Interval T F h)),
  (∀ (J K : TurmiteLean.Phase2.Interval T F h), TurmiteLean.Phase2.CurrentIntervalOrbit T F h U J K → Setoid.r J K) →
    (∀ (x : TurmiteLean.Phase3.SelectedSite A),
        Setoid.r (TurmiteLean.Phase3.siteInterval T F h x.val false)
          (TurmiteLean.Phase3.siteInterval T F h x.val true)) →
      ∀ (J K : TurmiteLean.Phase2.Interval T F h),
        TurmiteLean.Phase3.blockOf T F h U A J = TurmiteLean.Phase3.blockOf T F h U A K → Setoid.r J K
```

</details>

<details>
<summary><code>site_connected_empty_iff</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:478](../TurmiteLean/Phase3/InteractionBlocks.lean#L478). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.site_connected_empty_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F),
  A.sites = [] →
    ∀ (O P : TurmiteLean.Phase3.InteractionVertex T F h U), TurmiteLean.Phase3.SiteConnected T F h U A O P ↔ O = P
```

</details>

<details>
<summary><code>empty_selection_block_iff_native</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:492](../TurmiteLean/Phase3/InteractionBlocks.lean#L492). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.empty_selection_block_iff_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F),
  A.sites = [] →
    ∀ (J K : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.blockOf T F h U A J = TurmiteLean.Phase3.blockOf T F h U A K ↔
        TurmiteLean.Phase2.CurrentIntervalOrbit T F h U J K
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_first_returns</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:33](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L33). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_first_returns : ∀ (i : Fin 2) (s : Fin 4),
  TurmiteLean.SegmentExtraction.FirstReturn TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
    TurmiteLean.Phase3.InteractionBlocksExamples.c1F
    (TurmiteLean.ReconstructionExamples.indexedPort TurmiteLean.Phase3.InteractionBlocksExamples.c1F i s)
    (TurmiteLean.Phase3.InteractionBlocksExamples.c1Endpoint i s)
    (TurmiteLean.Phase3.InteractionBlocksExamples.c1Length i s)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_terminates</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:40](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L40). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates : TurmiteLean.SegmentExtraction.Terminates
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_extracted_matching</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:48](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L48). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_extracted_matching : ∀
  (p : TurmiteLean.Phase3.InteractionBlocksExamples.c1F.Port),
  (TurmiteLean.SegmentExtraction.matching TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F
          TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates).mate
      p =
    TurmiteLean.Phase3.InteractionBlocksExamples.c1ComputedMate p
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_entry_label</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:64](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L64). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_entry_label : ∀ (i : Fin 4),
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Label (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry i).val = i
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_entry_cover</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:68](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L68). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_entry_cover : ∀
  (p : TurmiteLean.Phase2.EntryPort TurmiteLean.Phase3.InteractionBlocksExamples.c1F),
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry (TurmiteLean.Phase3.InteractionBlocksExamples.c1Label p.val) = p
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_interval_cover</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:77](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L77). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_interval_cover : ∀
  (J :
    TurmiteLean.Phase2.Interval TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates),
  J =
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Label
        (TurmiteLean.Phase2.intervalEnd TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
            TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
            J).val)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_intervals_distinct</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:82](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L82). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
@TurmiteLean.Phase3.InteractionBlocksExamples.c1_intervals_distinct : ∀ {i j : Fin 4},
  i ≠ j →
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i ≠
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval j
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_successor_from_physical_pairing</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:92](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L92). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_successor_from_physical_pairing : ∀ (U : TurmiteLean.Configuration)
  (f : Fin 4 → Fin 4),
  (∀ (i : Fin 4),
      TurmiteLean.Phase3.InteractionBlocksExamples.c1ComputedMate
          ((TurmiteLean.SequentialRepairing.localMatching U TurmiteLean.Phase3.InteractionBlocksExamples.c1F).mate
            (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry i).val) =
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry (f i)).val) →
    ∀ (i : Fin 4),
      TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates U
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval (f i)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_old_successor</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:105](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L105). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_old_successor : ∀ (i : Fin 4),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval (TurmiteLean.Phase3.InteractionBlocksExamples.c1OldNext i)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_final_successor</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:108](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L108). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_final_successor : ∀ (i : Fin 4),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection)
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval (TurmiteLean.Phase3.InteractionBlocksExamples.c1FinalNext i)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_interval_label</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:115](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L115). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_interval_label : ∀ (i : Fin 4),
  TurmiteLean.Phase3.InteractionBlocksExamples.c1IntervalLabel
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
    i
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_native_classification</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:119](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L119). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_native_classification : ∀ (U : TurmiteLean.Configuration)
  (next : Fin 4 → Fin 4) (label : Fin 4 → Fin 2),
  (∀ (i : Fin 4),
      TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates U
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval (next i)) →
    (∀ (i : Fin 4), label (next i) = label i) →
      (∀ (i j : Fin 4), label i = label j → i = j ∨ next i = j) →
        ∀ (i j : Fin 4),
          TurmiteLean.Phase2.CurrentIntervalOrbit TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
              TurmiteLean.Phase3.InteractionBlocksExamples.c1F
              TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates U
              (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i)
              (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval j) ↔
            label i = label j
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_old_orbits</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:145](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L145). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_old_orbits : ∀ (i j : Fin 4),
  TurmiteLean.Phase2.CurrentIntervalOrbit TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i)
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval j) ↔
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Parity i = TurmiteLean.Phase3.InteractionBlocksExamples.c1Parity j
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_final_orbits</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:149](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L149). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_final_orbits : ∀ (i j : Fin 4),
  TurmiteLean.Phase2.CurrentIntervalOrbit TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection)
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i)
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval j) ↔
    TurmiteLean.Phase3.InteractionBlocksExamples.c1FinalLabel i =
      TurmiteLean.Phase3.InteractionBlocksExamples.c1FinalLabel j
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_native_count</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:154](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L154). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_native_count : ∀ (U : TurmiteLean.Configuration)
  (label : Fin 4 → Fin 2),
  (∀ (i j : Fin 4),
      TurmiteLean.Phase2.CurrentIntervalOrbit TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates U
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i)
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval j) ↔
        label i = label j) →
    (∀ (k : Fin 2), label (if k = 0 then 0 else 1) = k) →
      TurmiteLean.HasCardinality
        (TurmiteLean.Phase2.CurrentIntervalOrbitClass TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates U)
        2
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_two_old_and_final_orbits</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:169](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L169). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_two_old_and_final_orbits : TurmiteLean.HasCardinality
    (TurmiteLean.Phase2.CurrentIntervalOrbitClass TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old)
    2 ∧
  TurmiteLean.HasCardinality
    (TurmiteLean.Phase2.CurrentIntervalOrbitClass TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection))
    2
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_site_labels</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:174](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L174). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_site_labels : TurmiteLean.Phase3.siteInterval
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
      TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates TurmiteLean.Phase3.InteractionBlocksExamples.c1X
      false =
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval 0 ∧
  TurmiteLean.Phase3.siteInterval TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.InteractionBlocksExamples.c1X true =
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval 1 ∧
    TurmiteLean.Phase3.siteInterval TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Y false =
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval 2 ∧
      TurmiteLean.Phase3.siteInterval TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Y true =
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval 3
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_parallel_sites</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:189](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L189). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_parallel_sites : TurmiteLean.Phase3.InteractionBlocksExamples.c1SelectedX ≠
    TurmiteLean.Phase3.InteractionBlocksExamples.c1SelectedY ∧
  TurmiteLean.Phase3.siteVertexOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1SelectedX, false) =
      TurmiteLean.Phase3.siteVertexOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1SelectedY, false) ∧
    TurmiteLean.Phase3.siteVertexOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1SelectedX, true) =
        TurmiteLean.Phase3.siteVertexOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1SelectedY, true) ∧
      TurmiteLean.Phase3.siteVertexOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1SelectedX, false) ≠
        TurmiteLean.Phase3.siteVertexOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1SelectedX, true)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_one_block</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:219](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L219). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_one_block : ∀
  (J K :
    TurmiteLean.Phase2.Interval TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates),
  TurmiteLean.Phase3.blockOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection J =
    TurmiteLean.Phase3.blockOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection K
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_one_interaction_component</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:240](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L240). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_one_interaction_component : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.InteractionComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
    TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection)
  1
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_final_orbit_map_not_injective</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:249](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L249). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_final_orbit_map_not_injective : ∃ O P,
  O ≠ P ∧
    TurmiteLean.Phase3.nativeToInteraction TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection O =
      TurmiteLean.Phase3.nativeToInteraction TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection P
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_final_agrees</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:259](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L259). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_final_agrees : TurmiteLean.SequentialRepairing.AgreeOutside
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
  (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection)
  TurmiteLean.Phase3.InteractionBlocksExamples.c1F
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_two_actual_final_curves</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:273](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L273). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_two_actual_final_curves : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.AffectedComponents
    (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection))
  2
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_factor_from_entries</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:281](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L281). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_factor_from_entries : ∀
  (x : TurmiteLean.Phase3.InteractionBlocksExamples.c1F.CellIn) (f : Fin 4 → Fin 4),
  (∀ (i : Fin 4),
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F.global
          (TurmiteLean.Phase2.cellEntryMap TurmiteLean.Phase3.InteractionBlocksExamples.c1F x
              (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry i)).val =
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F.global
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry (f i)).val) →
    ∀ (i : Fin 4),
      TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates x
          (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval (f i)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_factor_tables</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:292](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L292). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_factor_tables : ∀ (i : Fin 4),
  TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.InteractionBlocksExamples.c1X (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval
        (TurmiteLean.Phase3.InteractionBlocksExamples.c1FactorX i) ∧
    TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Y (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval (TurmiteLean.Phase3.InteractionBlocksExamples.c1FactorY i)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_selected_orders_perm</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:297](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L297). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_selected_orders_perm : TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection.sites.Perm
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Reverse.sites
```

</details>

<details>
<summary><code>InteractionBlocksExamples.c1_orders_same_permutation_blocks</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:299](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L299). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_orders_same_permutation_blocks : TurmiteLean.Phase2.currentSegmentPermutation
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
      TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection) =
    TurmiteLean.Phase2.currentSegmentPermutation TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Reverse) ∧
  ∀
    (J K :
      TurmiteLean.Phase2.Interval TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates),
    TurmiteLean.Phase3.blockOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection
          J =
        TurmiteLean.Phase3.blockOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection
          K ↔
      TurmiteLean.Phase3.blockOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Reverse J =
        TurmiteLean.Phase3.blockOf TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
          TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Reverse K
```

</details>

<details>
<summary><code>InteractionBlocksExamples.empty_no_components</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:308](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L308). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.empty_no_components : ∀ (T U : TurmiteLean.Configuration)
  (κ :
    TurmiteLean.Phase3.InteractionComponent T TurmiteLean.GeometricExamples.empty ⋯ U
      (TurmiteLean.Phase3.InteractionBlocksExamples.noSites TurmiteLean.GeometricExamples.empty)),
  False
```

</details>

<details>
<summary><code>InteractionBlocksExamples.empty_selection_no_edges</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:315](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L315). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.empty_selection_no_edges : ∀ (F : TurmiteLean.ExchangedCells)
  (x : TurmiteLean.Phase3.SelectedSite (TurmiteLean.Phase3.InteractionBlocksExamples.noSites F)), False
```

</details>

<details>
<summary><code>InteractionBlocksExamples.single_blank_fixed_power</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:319](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L319). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.single_blank_fixed_power : ∀ (n : Nat) (i : Fin 2),
  TurmiteLean.Phase2.currentIntervalPower TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      TurmiteLean.GeometricExamples.blank n
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
    TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i
```

</details>

<details>
<summary><code>InteractionBlocksExamples.single_blank_distinct_base_orbits</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:326](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L326). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.single_blank_distinct_base_orbits : ¬TurmiteLean.Phase2.CurrentIntervalOrbit
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯ TurmiteLean.GeometricExamples.blank
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 0)
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 1)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.empty_selection_isolated</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:333](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L333). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.empty_selection_isolated : TurmiteLean.Phase3.blockOf
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯ TurmiteLean.GeometricExamples.blank
    (TurmiteLean.Phase3.InteractionBlocksExamples.noSites TurmiteLean.GeometricExamples.single)
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 0) ≠
  TurmiteLean.Phase3.blockOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
    TurmiteLean.GeometricExamples.blank
    (TurmiteLean.Phase3.InteractionBlocksExamples.noSites TurmiteLean.GeometricExamples.single)
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 1)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.single_join_loop_incidence</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:343](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L343). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.single_join_loop_incidence : TurmiteLean.Phase2.currentIntervalOrbitClass
      TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯ TurmiteLean.GeometricExamples.blank
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 0) ≠
    TurmiteLean.Phase2.currentIntervalOrbitClass TurmiteLean.GeometricExamples.blank
      TurmiteLean.GeometricExamples.single ⋯ TurmiteLean.GeometricExamples.blank
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 1) ∧
  TurmiteLean.Phase2.currentIntervalOrbitClass TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
        TurmiteLean.GeometricExamples.sharedOld
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates 0) =
      TurmiteLean.Phase2.currentIntervalOrbitClass TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
        TurmiteLean.GeometricExamples.sharedOld
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates 1) ∧
    TurmiteLean.Phase3.SiteAdjacent TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        TurmiteLean.GeometricExamples.blank TurmiteLean.Phase3.InteractionBlocksExamples.singleSelection
        (TurmiteLean.Phase2.currentIntervalOrbitClass TurmiteLean.GeometricExamples.blank
          TurmiteLean.GeometricExamples.single ⋯ TurmiteLean.GeometricExamples.blank
          (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 0))
        (TurmiteLean.Phase2.currentIntervalOrbitClass TurmiteLean.GeometricExamples.blank
          TurmiteLean.GeometricExamples.single ⋯ TurmiteLean.GeometricExamples.blank
          (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 1)) ∧
      TurmiteLean.Phase3.SiteAdjacent TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.Phase3.InteractionBlocksExamples.singleSelection
        (TurmiteLean.Phase2.currentIntervalOrbitClass TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
          TurmiteLean.GeometricExamples.sharedOld
          (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.shared_terminates 0))
        (TurmiteLean.Phase2.currentIntervalOrbitClass TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
          TurmiteLean.GeometricExamples.sharedOld
          (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.shared_terminates 0))
```

</details>

<details>
<summary><code>InteractionBlocksExamples.adjacent_empty_interval_and_distinct_sites</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:365](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L365). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.adjacent_empty_interval_and_distinct_sites : TurmiteLean.SegmentExtraction.FirstReturn
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
    (TurmiteLean.Phase2.SwitchExamples.adjEntry 3).val TurmiteLean.GeometricExamples.adjacentEast 0 ∧
  TurmiteLean.Phase2.SwitchExamples.adjInterval 3 ≠ TurmiteLean.Phase2.SwitchExamples.adjInterval 2 ∧
    TurmiteLean.Phase3.InteractionBlocksExamples.adjacentSelectedX ≠
        TurmiteLean.Phase3.InteractionBlocksExamples.adjacentSelectedY ∧
      TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
            TurmiteLean.Phase2.SwitchExamples.adjY (TurmiteLean.Phase2.SwitchExamples.adjInterval 3) =
          TurmiteLean.Phase2.SwitchExamples.adjInterval 2 ∧
        TurmiteLean.Phase3.blockOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
            TurmiteLean.GeometricExamples.blank TurmiteLean.Phase3.InteractionBlocksExamples.adjacentSelection
            (TurmiteLean.Phase2.SwitchExamples.adjInterval 3) =
          TurmiteLean.Phase3.blockOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
            TurmiteLean.GeometricExamples.blank TurmiteLean.Phase3.InteractionBlocksExamples.adjacentSelection
            (TurmiteLean.Phase2.SwitchExamples.adjInterval 2)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.shared_cell_identities_not_collapsed</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:381](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L381). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.shared_cell_identities_not_collapsed : (TurmiteLean.Phase3.oldVisitArc
        TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single
        (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val ≠
    (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single
        (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val ∧
  TurmiteLean.GeometricExamples.blank.arcCell
        (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val =
      TurmiteLean.GeometricExamples.blank.arcCell
        (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val ∧
    TurmiteLean.Phase3.blockOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        TurmiteLean.GeometricExamples.blank
        (TurmiteLean.Phase3.InteractionBlocksExamples.noSites TurmiteLean.GeometricExamples.single)
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 0) ≠
      TurmiteLean.Phase3.blockOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        TurmiteLean.GeometricExamples.blank
        (TurmiteLean.Phase3.InteractionBlocksExamples.noSites TurmiteLean.GeometricExamples.single)
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 1)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.sep_mixed_agrees</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:394](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L394). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.sep_mixed_agrees : TurmiteLean.SequentialRepairing.AgreeOutside
  TurmiteLean.GeometricExamples.blank TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed
  TurmiteLean.GeometricExamples.separated
```

</details>

<details>
<summary><code>InteractionBlocksExamples.sep_mixed_first_successor</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:403](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L403). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.sep_mixed_first_successor : TurmiteLean.Phase2.currentSuccessor
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
    TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed
    (TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      TurmiteLean.Phase3.InteractionBlocksExamples.sepX false) =
  TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
    TurmiteLean.Phase3.InteractionBlocksExamples.sepX true
```

</details>

<details>
<summary><code>InteractionBlocksExamples.sep_mixed_far_fixed</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:418](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L418). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.sep_mixed_far_fixed : ∀ (b : Bool),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed
      (TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
        TurmiteLean.Phase3.InteractionBlocksExamples.sepY b) =
    TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      TurmiteLean.Phase3.InteractionBlocksExamples.sepY b
```

</details>

<details>
<summary><code>InteractionBlocksExamples.sep_mixed_far_not_native</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:427](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L427). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.sep_mixed_far_not_native : ¬TurmiteLean.Phase2.CurrentIntervalOrbit
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
    TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed
    (TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      TurmiteLean.Phase3.InteractionBlocksExamples.sepY false)
    (TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      TurmiteLean.Phase3.InteractionBlocksExamples.sepY true)
```

</details>

<details>
<summary><code>InteractionBlocksExamples.orders_same_final_different_first_event</code></summary>

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:441](../TurmiteLean/Phase3/InteractionBlocksExamples.lean#L441). D5b.3. Supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement; MECHANISM lines 17900–17917.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U, site selection; generic invariant-setoid premises explicit. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.orders_same_final_different_first_event : TurmiteLean.Phase2.currentSegmentPermutation
      TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed
        TurmiteLean.Phase3.InteractionBlocksExamples.sepXY) =
    TurmiteLean.Phase2.currentSegmentPermutation TurmiteLean.GeometricExamples.blank
      TurmiteLean.GeometricExamples.separated ⋯
      (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed
        TurmiteLean.Phase3.InteractionBlocksExamples.sepYX) ∧
  (∀ (J K : TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯),
      TurmiteLean.Phase3.blockOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
            TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed TurmiteLean.Phase3.InteractionBlocksExamples.sepXY J =
          TurmiteLean.Phase3.blockOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
            TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed TurmiteLean.Phase3.InteractionBlocksExamples.sepXY K ↔
        TurmiteLean.Phase3.blockOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
            TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed TurmiteLean.Phase3.InteractionBlocksExamples.sepYX J =
          TurmiteLean.Phase3.blockOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
            TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed TurmiteLean.Phase3.InteractionBlocksExamples.sepYX
            K) ∧
    TurmiteLean.LocalSurgery.Split TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed (0, 0) ∧
      TurmiteLean.LocalSurgery.Join TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed (4, 0)
```

</details>

<details>
<summary><code>normalize_old_entry</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:18](../TurmiteLean/Phase3/LocalIncidence.lean#L18). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.normalize_old_entry : ∀ (T : TurmiteLean.Configuration) (r : TurmiteLean.LatticeHalfEdge),
  TurmiteLean.TruchetOrientation.isEntry (TurmiteLean.Phase3.normalizeOld T r) = true
```

</details>

<details>
<summary><code>normalize_old_internal</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:23](../TurmiteLean/Phase3/LocalIncidence.lean#L23). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.normalize_old_internal : ∀ (T : TurmiteLean.Configuration) (r : TurmiteLean.LatticeHalfEdge),
  TurmiteLean.Phase3.normalizeOld T (T.internal r) = TurmiteLean.Phase3.normalizeOld T r
```

</details>

<details>
<summary><code>normalize_old_cell</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:28](../TurmiteLean/Phase3/LocalIncidence.lean#L28). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.normalize_old_cell : ∀ (T : TurmiteLean.Configuration) (r : TurmiteLean.LatticeHalfEdge),
  (TurmiteLean.Phase3.normalizeOld T r).cell = r.cell
```

</details>

<details>
<summary><code>old_arc_entry_flag</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:42](../TurmiteLean/Phase3/LocalIncidence.lean#L42). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_arc_entry_flag : ∀ (T : TurmiteLean.Configuration) (a : T.Arc),
  TurmiteLean.TruchetOrientation.isEntry (TurmiteLean.Phase3.oldArcEntry T a) = true
```

</details>

<details>
<summary><code>old_arc_entry_cell</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:47](../TurmiteLean/Phase3/LocalIncidence.lean#L47). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_arc_entry_cell : ∀ (T : TurmiteLean.Configuration) (a : T.Arc),
  (TurmiteLean.Phase3.oldArcEntry T a).cell = T.arcCell a
```

</details>

<details>
<summary><code>old_arc_entry_at_entry</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:52](../TurmiteLean/Phase3/LocalIncidence.lean#L52). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_arc_entry_at_entry : ∀ (T : TurmiteLean.Configuration) (r : TurmiteLean.LatticeHalfEdge),
  TurmiteLean.TruchetOrientation.isEntry r = true → TurmiteLean.Phase3.oldArcEntry T (T.arc r) = r
```

</details>

<details>
<summary><code>old_arc_entry_realizes</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:57](../TurmiteLean/Phase3/LocalIncidence.lean#L57). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_arc_entry_realizes : ∀ (T : TurmiteLean.Configuration) (a : T.Arc),
  T.arc (TurmiteLean.Phase3.oldArcEntry T a) = a
```

</details>

<details>
<summary><code>old_visit_arc_cell</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:70](../TurmiteLean/Phase3/LocalIncidence.lean#L70). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_visit_arc_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (v : TurmiteLean.Phase3.OldVisit F), T.arcCell (TurmiteLean.Phase3.oldVisitArc T F v).val = v.val.cell.val
```

</details>

<details>
<summary><code>old_arc_visit_global</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:80](../TurmiteLean/Phase3/LocalIncidence.lean#L80). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_arc_visit_global : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F),
  F.global (TurmiteLean.Phase3.oldArcVisit T F a).val = TurmiteLean.Phase3.oldArcEntry T a.val
```

</details>

<details>
<summary><code>old_arc_visit_cell</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:83](../TurmiteLean/Phase3/LocalIncidence.lean#L83). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_arc_visit_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F), (TurmiteLean.Phase3.oldArcVisit T F a).val.cell.val = T.arcCell a.val
```

</details>

<details>
<summary><code>old_visit_arc_injective</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:87](../TurmiteLean/Phase3/LocalIncidence.lean#L87). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_visit_arc_injective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  {v w : TurmiteLean.Phase3.OldVisit F},
  TurmiteLean.Phase3.oldVisitArc T F v = TurmiteLean.Phase3.oldVisitArc T F w → v = w
```

</details>

<details>
<summary><code>old_visit_arc_left_inv</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:98](../TurmiteLean/Phase3/LocalIncidence.lean#L98). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_visit_arc_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (v : TurmiteLean.Phase3.OldVisit F), TurmiteLean.Phase3.oldArcVisit T F (TurmiteLean.Phase3.oldVisitArc T F v) = v
```

</details>

<details>
<summary><code>old_visit_arc_right_inv</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:105](../TurmiteLean/Phase3/LocalIncidence.lean#L105). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_visit_arc_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F), TurmiteLean.Phase3.oldVisitArc T F (TurmiteLean.Phase3.oldArcVisit T F a) = a
```

</details>

<details>
<summary><code>opposite_old_visit_involutive</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:119](../TurmiteLean/Phase3/LocalIncidence.lean#L119). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.opposite_old_visit_involutive : ∀ (F : TurmiteLean.ExchangedCells)
  (v : TurmiteLean.Phase3.OldVisit F), TurmiteLean.Phase2.oppositeEntry F (TurmiteLean.Phase2.oppositeEntry F v) = v
```

</details>

<details>
<summary><code>other_old_arc_at_visit</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:129](../TurmiteLean/Phase3/LocalIncidence.lean#L129). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.other_old_arc_at_visit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase3.otherOldArc T F (TurmiteLean.Phase3.oldVisitArc T F v) =
    TurmiteLean.Phase3.oldVisitArc T F (TurmiteLean.Phase2.oppositeEntry F v)
```

</details>

<details>
<summary><code>other_old_arc_involutive</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:135](../TurmiteLean/Phase3/LocalIncidence.lean#L135). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.other_old_arc_involutive : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F), TurmiteLean.Phase3.otherOldArc T F (TurmiteLean.Phase3.otherOldArc T F a) = a
```

</details>

<details>
<summary><code>other_old_arc_distinct</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:140](../TurmiteLean/Phase3/LocalIncidence.lean#L140). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.other_old_arc_distinct : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F), TurmiteLean.Phase3.otherOldArc T F a ≠ a
```

</details>

<details>
<summary><code>other_old_arc_same_cell</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:148](../TurmiteLean/Phase3/LocalIncidence.lean#L148). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.other_old_arc_same_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F), T.arcCell (TurmiteLean.Phase3.otherOldArc T F a).val = T.arcCell a.val
```

</details>

<details>
<summary><code>old_arcs_at_visit</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:155](../TurmiteLean/Phase3/LocalIncidence.lean#L155). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_arcs_at_visit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (v : TurmiteLean.Phase3.OldVisit F) (a : TurmiteLean.Phase3.OldArcInF T F),
  T.arcCell a.val = v.val.cell.val ↔
    a = TurmiteLean.Phase3.oldVisitArc T F v ∨
      a = TurmiteLean.Phase3.oldVisitArc T F (TurmiteLean.Phase2.oppositeEntry F v)
```

</details>

<details>
<summary><code>exactly_two_old_arcs</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:170](../TurmiteLean/Phase3/LocalIncidence.lean#L170). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.exactly_two_old_arcs : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (x : F.CellIn),
  ∃ a b,
    a ≠ b ∧
      T.arcCell a.val = x.val ∧
        T.arcCell b.val = x.val ∧ ∀ (c : TurmiteLean.Phase3.OldArcInF T F), T.arcCell c.val = x.val ↔ c = a ∨ c = b
```

</details>

<details>
<summary><code>no_old_visit_of_empty</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:182](../TurmiteLean/Phase3/LocalIncidence.lean#L182). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.no_old_visit_of_empty : ∀ (F : TurmiteLean.ExchangedCells),
  F.cells = [] → ∀ (v : TurmiteLean.Phase3.OldVisit F), False
```

</details>

<details>
<summary><code>no_old_arc_of_empty</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:186](../TurmiteLean/Phase3/LocalIncidence.lean#L186). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.no_old_arc_of_empty : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells),
  F.cells = [] → ∀ (a : TurmiteLean.Phase3.OldArcInF T F), False
```

</details>

<details>
<summary><code>incoming_old_end</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:210](../TurmiteLean/Phase3/LocalIncidence.lean#L210). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.incoming_old_end : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.intervalEnd T F h (TurmiteLean.Phase3.incomingOld T F h v) = v
```

</details>

<details>
<summary><code>outgoing_old_start</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:213](../TurmiteLean/Phase3/LocalIncidence.lean#L213). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.outgoing_old_start : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.intervalStart T F h (TurmiteLean.Phase3.outgoingOld T F h v) =
    (TurmiteLean.Phase2.currentPairingBijection T F).toFun v
```

</details>

<details>
<summary><code>outgoing_old_edge</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:217](../TurmiteLean/Phase3/LocalIncidence.lean#L217). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.outgoing_old_edge : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  (TurmiteLean.SegmentExtraction.matching T F h).edge ((TurmiteLean.SequentialRepairing.localMatching T F).mate v.val) =
    TurmiteLean.Phase3.outgoingOld T F h v
```

</details>

<details>
<summary><code>outgoing_old_start_visit</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:223](../TurmiteLean/Phase3/LocalIncidence.lean#L223). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.outgoing_old_start_visit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase3.oldStartVisit T F h (TurmiteLean.Phase3.outgoingOld T F h v) = v
```

</details>

<details>
<summary><code>outgoing_old_of_start</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:229](../TurmiteLean/Phase3/LocalIncidence.lean#L229). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.outgoing_old_of_start : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.outgoingOld T F h (TurmiteLean.Phase3.oldStartVisit T F h J) = J
```

</details>

<details>
<summary><code>incoming_old_of_end</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:235](../TurmiteLean/Phase3/LocalIncidence.lean#L235). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.incoming_old_of_end : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.incomingOld T F h (TurmiteLean.Phase3.oldEndVisit T F h J) = J
```

</details>

<details>
<summary><code>old_visit_flanks</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:238](../TurmiteLean/Phase3/LocalIncidence.lean#L238). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_visit_flanks : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.currentSuccessor T F h T (TurmiteLean.Phase3.incomingOld T F h v) =
    TurmiteLean.Phase3.outgoingOld T F h v
```

</details>

<details>
<summary><code>old_incoming_outgoing_orbit</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:243](../TurmiteLean/Phase3/LocalIncidence.lean#L243). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_incoming_outgoing_orbit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h T (TurmiteLean.Phase3.incomingOld T F h v)
    (TurmiteLean.Phase3.outgoingOld T F h v)
```

</details>

<details>
<summary><code>old_incoming_outgoing_owner</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:248](../TurmiteLean/Phase3/LocalIncidence.lean#L248). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.old_incoming_outgoing_owner : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h T (TurmiteLean.Phase3.incomingOld T F h v) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h T (TurmiteLean.Phase3.outgoingOld T F h v)
```

</details>

<details>
<summary><code>final_visit_routing</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:254](../TurmiteLean/Phase3/LocalIncidence.lean#L254). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_visit_routing : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) (TurmiteLean.Phase3.incomingOld T F h v) =
    TurmiteLean.Phase3.outgoingOld T F h (TurmiteLean.Phase2.oppositeEntry F v)
```

</details>

<details>
<summary><code>final_flanking_predecessor</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:260](../TurmiteLean/Phase3/LocalIncidence.lean#L260). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_flanking_predecessor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) (TurmiteLean.Phase3.leftOldFlank T F h J) = J
```

</details>

<details>
<summary><code>final_flanking_successor</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:265](../TurmiteLean/Phase3/LocalIncidence.lean#L265). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_flanking_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J = TurmiteLean.Phase3.rightOldFlank T F h J
```

</details>

<details>
<summary><code>final_flanking</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidence.lean:273](../TurmiteLean/Phase3/LocalIncidence.lean#L273). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.final_flanking : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) (TurmiteLean.Phase3.leftOldFlank T F h J) = J ∧
    TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J = TurmiteLean.Phase3.rightOldFlank T F h J
```

</details>

<details>
<summary><code>LocalIncidenceExamples.empty_no_objects</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:8](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L8). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.empty_no_objects : ∀ (T : TurmiteLean.Configuration),
  (∀ (_v : TurmiteLean.Phase3.OldVisit TurmiteLean.GeometricExamples.empty), False) ∧
    (∀ (_a : TurmiteLean.Phase3.OldArcInF T TurmiteLean.GeometricExamples.empty), False) ∧
      ∀ (_J : TurmiteLean.Phase2.Interval T TurmiteLean.GeometricExamples.empty ⋯), False
```

</details>

<details>
<summary><code>LocalIncidenceExamples.single_visit_distinct</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:14](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L14). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.single_visit_distinct : TurmiteLean.Phase2.SwitchExamples.singleEntry 0 ≠
  TurmiteLean.Phase2.SwitchExamples.singleEntry 1
```

</details>

<details>
<summary><code>LocalIncidenceExamples.singleton_actual_arcs</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:16](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L16). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_actual_arcs : ∀ (T : TurmiteLean.Configuration),
  (TurmiteLean.Phase3.oldVisitArc T TurmiteLean.GeometricExamples.single
          (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val ≠
      (TurmiteLean.Phase3.oldVisitArc T TurmiteLean.GeometricExamples.single
          (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val ∧
    T.arcCell
        (TurmiteLean.Phase3.oldVisitArc T TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val =
      T.arcCell
        (TurmiteLean.Phase3.oldVisitArc T TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val
```

</details>

<details>
<summary><code>LocalIncidenceExamples.singleton_physical_old_pairs</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:26](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L26). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_physical_old_pairs : TurmiteLean.GeometricExamples.blank.internal
      { cell := (0, 0), side := TurmiteLean.Side.north } =
    { cell := (0, 0), side := TurmiteLean.Side.east } ∧
  TurmiteLean.GeometricExamples.blank.internal { cell := (0, 0), side := TurmiteLean.Side.south } =
      { cell := (0, 0), side := TurmiteLean.Side.west } ∧
    TurmiteLean.GeometricExamples.sharedOld.internal { cell := (0, 0), side := TurmiteLean.Side.north } =
        { cell := (0, 0), side := TurmiteLean.Side.west } ∧
      TurmiteLean.GeometricExamples.sharedOld.internal { cell := (0, 0), side := TurmiteLean.Side.south } =
        { cell := (0, 0), side := TurmiteLean.Side.east }
```

</details>

<details>
<summary><code>LocalIncidenceExamples.singleton_opposite_table</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:32](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L32). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_opposite_table : ∀ (i : Fin 2),
  TurmiteLean.Phase2.oppositeEntry TurmiteLean.GeometricExamples.single
      (TurmiteLean.Phase2.SwitchExamples.singleEntry i) =
    TurmiteLean.Phase2.SwitchExamples.singleEntry (TurmiteLean.Phase2.SwitchExamples.singleSwap i)
```

</details>

<details>
<summary><code>LocalIncidenceExamples.single_swap_twice</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:37](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L37). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.single_swap_twice : ∀ (i : Fin 2),
  TurmiteLean.Phase2.SwitchExamples.singleSwap (TurmiteLean.Phase2.SwitchExamples.singleSwap i) = i
```

</details>

<details>
<summary><code>LocalIncidenceExamples.singleton_start_port</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:41](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L41). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_start_port : ∀ (T : TurmiteLean.Configuration)
  (h : TurmiteLean.SegmentExtraction.Terminates T TurmiteLean.GeometricExamples.single),
  (∀ (p : TurmiteLean.GeometricExamples.single.Port),
      (TurmiteLean.SegmentExtraction.matching T TurmiteLean.GeometricExamples.single h).mate p =
        TurmiteLean.GeometricExamples.singleBlankEndpoint p.side) →
    ∀ (i : Fin 2),
      (TurmiteLean.Phase2.intervalStart T TurmiteLean.GeometricExamples.single h
            (TurmiteLean.Phase2.SwitchExamples.singleInterval T h i)).val =
        TurmiteLean.GeometricExamples.singleBlankEndpoint (TurmiteLean.Phase2.SwitchExamples.singleEntry i).val.side
```

</details>

<details>
<summary><code>LocalIncidenceExamples.singleton_blank_outgoing</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:47](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L47). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_blank_outgoing : ∀ (i : Fin 2),
  TurmiteLean.Phase3.outgoingOld TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase2.SwitchExamples.singleEntry i) =
    TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i
```

</details>

<details>
<summary><code>LocalIncidenceExamples.singleton_shared_outgoing</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:58](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L58). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_shared_outgoing : ∀ (i : Fin 2),
  TurmiteLean.Phase3.outgoingOld TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates (TurmiteLean.Phase2.SwitchExamples.singleEntry i) =
    TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
      TurmiteLean.GeometricExamples.shared_terminates (TurmiteLean.Phase2.SwitchExamples.singleSwap i)
```

</details>

<details>
<summary><code>LocalIncidenceExamples.singleton_blank_start_visit</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:69](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L69). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_blank_start_visit : ∀ (i : Fin 2),
  TurmiteLean.Phase3.oldStartVisit TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
    TurmiteLean.Phase2.SwitchExamples.singleEntry i
```

</details>

<details>
<summary><code>LocalIncidenceExamples.singleton_shared_start_visit</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:79](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L79). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_shared_start_visit : ∀ (i : Fin 2),
  TurmiteLean.Phase3.oldStartVisit TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i) =
    TurmiteLean.Phase2.SwitchExamples.singleEntry (TurmiteLean.Phase2.SwitchExamples.singleSwap i)
```

</details>

<details>
<summary><code>LocalIncidenceExamples.singleton_blank_flanks</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:89](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L89). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_blank_flanks : ∀ (i : Fin 2),
  TurmiteLean.Phase3.leftOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleSwap i) ∧
    TurmiteLean.Phase3.rightOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleSwap i)
```

</details>

<details>
<summary><code>LocalIncidenceExamples.singleton_shared_flanks</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:102](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L102). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_shared_flanks : ∀ (i : Fin 2),
  TurmiteLean.Phase3.leftOldFlank TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i ∧
    TurmiteLean.Phase3.rightOldFlank TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i
```

</details>

<details>
<summary><code>LocalIncidenceExamples.singleton_final_tables</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:116](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L116). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_final_tables : ∀ (i : Fin 2),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.blank)
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleSwap i) ∧
    TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates
        (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld)
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i
```

</details>

<details>
<summary><code>LocalIncidenceExamples.adjacent_opposite_table</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:132](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L132). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.adjacent_opposite_table : ∀ (i : Fin 4),
  TurmiteLean.Phase2.oppositeEntry TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.Phase2.SwitchExamples.adjEntry i) =
    TurmiteLean.Phase2.SwitchExamples.adjEntry (TurmiteLean.Phase3.LocalIncidenceExamples.adjacentOpposite i)
```

</details>

<details>
<summary><code>LocalIncidenceExamples.adjacent_outgoing_table</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:137](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L137). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.adjacent_outgoing_table : ∀ (i : Fin 4),
  TurmiteLean.Phase3.outgoingOld TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      (TurmiteLean.Phase2.SwitchExamples.adjEntry i) =
    TurmiteLean.Phase2.SwitchExamples.adjInterval (TurmiteLean.Phase2.SwitchExamples.piNone i)
```

</details>

<details>
<summary><code>LocalIncidenceExamples.adjacent_old_start_table</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:147](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L147). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.adjacent_old_start_table : ∀ (i : Fin 4),
  TurmiteLean.Phase3.oldStartVisit TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      (TurmiteLean.Phase2.SwitchExamples.adjInterval i) =
    TurmiteLean.Phase2.SwitchExamples.adjEntry (TurmiteLean.Phase2.SwitchExamples.piNone i)
```

</details>

<details>
<summary><code>LocalIncidenceExamples.adjacent_flank_tables</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:156](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L156). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.adjacent_flank_tables : ∀ (i : Fin 4),
  TurmiteLean.Phase3.leftOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase2.SwitchExamples.adjInterval i) =
      TurmiteLean.Phase2.SwitchExamples.adjInterval (TurmiteLean.Phase3.LocalIncidenceExamples.adjacentLeft i) ∧
    TurmiteLean.Phase3.rightOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase2.SwitchExamples.adjInterval i) =
      TurmiteLean.Phase2.SwitchExamples.adjInterval (TurmiteLean.Phase3.LocalIncidenceExamples.adjacentRight i)
```

</details>

<details>
<summary><code>LocalIncidenceExamples.adjacent_empty_flanks</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:172](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L172). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.adjacent_empty_flanks : TurmiteLean.SegmentExtraction.FirstReturn
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
    (TurmiteLean.Phase2.SwitchExamples.adjEntry 3).val TurmiteLean.GeometricExamples.adjacentEast 0 ∧
  (TurmiteLean.Phase3.oldEndVisit TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
          (TurmiteLean.Phase2.SwitchExamples.adjInterval 3)).val =
      TurmiteLean.GeometricExamples.adjacentWest ∧
    (TurmiteLean.Phase2.intervalStart TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
            (TurmiteLean.Phase2.SwitchExamples.adjInterval 3)).val =
        TurmiteLean.GeometricExamples.adjacentEast ∧
      TurmiteLean.Phase3.leftOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
            (TurmiteLean.Phase2.SwitchExamples.adjInterval 3) =
          TurmiteLean.Phase2.SwitchExamples.adjInterval 1 ∧
        TurmiteLean.Phase3.rightOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
              (TurmiteLean.Phase2.SwitchExamples.adjInterval 3) =
            TurmiteLean.Phase2.SwitchExamples.adjInterval 2 ∧
          TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
                ⋯ (TurmiteLean.GeometricExamples.adjacent.switchConfiguration TurmiteLean.GeometricExamples.blank)
                (TurmiteLean.Phase2.SwitchExamples.adjInterval 1) =
              TurmiteLean.Phase2.SwitchExamples.adjInterval 3 ∧
            TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank
                TurmiteLean.GeometricExamples.adjacent ⋯
                (TurmiteLean.GeometricExamples.adjacent.switchConfiguration TurmiteLean.GeometricExamples.blank)
                (TurmiteLean.Phase2.SwitchExamples.adjInterval 3) =
              TurmiteLean.Phase2.SwitchExamples.adjInterval 2
```

</details>

<details>
<summary><code>LocalIncidenceExamples.shared_fixed_flanks_and_arcs</code></summary>

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:185](../TurmiteLean/Phase3/LocalIncidenceExamples.lean#L185). D5b.1. Supporting P3 unified local routing; §12gj S4; referee4 §3.1; MECHANISM lines 17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F; h for intervals; no marking. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.shared_fixed_flanks_and_arcs : (∀ (i : Fin 2),
    TurmiteLean.Phase3.leftOldFlank TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          TurmiteLean.GeometricExamples.shared_terminates
          (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.shared_terminates i) =
        TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates i ∧
      TurmiteLean.Phase3.rightOldFlank TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          TurmiteLean.GeometricExamples.shared_terminates
          (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.shared_terminates i) =
        TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates i) ∧
  (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val ≠
      (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val ∧
    TurmiteLean.GeometricExamples.sharedOld.arcCell
        (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val =
      TurmiteLean.GeometricExamples.sharedOld.arcCell
        (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val
```

</details>

<details>
<summary><code>route_normalize_entry</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:25](../TurmiteLean/Phase3/RoutingHypergraph.lean#L25). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_normalize_entry : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (p : F.Port), TurmiteLean.Phase2.IsEntry F (TurmiteLean.Phase3.routeNormalize U F p)
```

</details>

<details>
<summary><code>route_normalize_mate</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:29](../TurmiteLean/Phase3/RoutingHypergraph.lean#L29). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_normalize_mate : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (p : F.Port),
  TurmiteLean.Phase3.routeNormalize U F ((TurmiteLean.SequentialRepairing.localMatching U F).mate p) =
    TurmiteLean.Phase3.routeNormalize U F p
```

</details>

<details>
<summary><code>route_edge_entry_at_entry</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:46](../TurmiteLean/Phase3/RoutingHypergraph.lean#L46). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_edge_entry_at_entry : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (p : TurmiteLean.Phase2.EntryPort F),
  TurmiteLean.Phase3.routeEdgeEntry U F (TurmiteLean.Phase3.routeEdgeOf U F p.val) = p
```

</details>

<details>
<summary><code>route_edge_entry_edge</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:52](../TurmiteLean/Phase3/RoutingHypergraph.lean#L52). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_edge_entry_edge : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F),
  TurmiteLean.Phase3.routeEdgeOf U F (TurmiteLean.Phase3.routeEdgeEntry U F a).val = a
```

</details>

<details>
<summary><code>route_edge_exit_edge</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:66](../TurmiteLean/Phase3/RoutingHypergraph.lean#L66). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_edge_exit_edge : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F),
  TurmiteLean.Phase3.routeEdgeOf U F (TurmiteLean.Phase3.routeEdgeExit U F a).val = a
```

</details>

<details>
<summary><code>route_edge_darts_distinct</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:70](../TurmiteLean/Phase3/RoutingHypergraph.lean#L70). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_edge_darts_distinct : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F),
  (TurmiteLean.Phase3.routeEdgeExit U F a).val ≠ (TurmiteLean.Phase3.routeEdgeEntry U F a).val
```

</details>

<details>
<summary><code>route_edge_darts_exact</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:74](../TurmiteLean/Phase3/RoutingHypergraph.lean#L74). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_edge_darts_exact : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F) (p : F.Port),
  TurmiteLean.Phase3.routeEdgeOf U F p = a ↔
    p = (TurmiteLean.Phase3.routeEdgeEntry U F a).val ∨ p = (TurmiteLean.Phase3.routeEdgeExit U F a).val
```

</details>

<details>
<summary><code>route_edge_entry_unique</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:85](../TurmiteLean/Phase3/RoutingHypergraph.lean#L85). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_edge_entry_unique : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F) (p : TurmiteLean.Phase2.EntryPort F),
  TurmiteLean.Phase3.routeEdgeOf U F p.val = a → p = TurmiteLean.Phase3.routeEdgeEntry U F a
```

</details>

<details>
<summary><code>route_edge_exit_unique</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:90](../TurmiteLean/Phase3/RoutingHypergraph.lean#L90). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_edge_exit_unique : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F) (p : TurmiteLean.Phase2.ExitPort F),
  TurmiteLean.Phase3.routeEdgeOf U F p.val = a → p = TurmiteLean.Phase3.routeEdgeExit U F a
```

</details>

<details>
<summary><code>route_edge_cardinality</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:100](../TurmiteLean/Phase3/RoutingHypergraph.lean#L100). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_edge_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F →
    ∀ (U : TurmiteLean.Configuration), TurmiteLean.HasCardinality (TurmiteLean.Phase3.RouteEdge U F) (2 * F.size)
```

</details>

<details>
<summary><code>route_vertex_cardinality</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:105](../TurmiteLean/Phase3/RoutingHypergraph.lean#L105). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_vertex_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F),
  TurmiteLean.HasCardinality (TurmiteLean.Phase3.RouteVertex T F h) (2 * F.size)
```

</details>

<details>
<summary><code>route_dart_cardinality</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:108](../TurmiteLean/Phase3/RoutingHypergraph.lean#L108). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_dart_cardinality : ∀ (F : TurmiteLean.ExchangedCells),
  TurmiteLean.HasCardinality (TurmiteLean.Phase3.RouteDart F) (4 * F.size)
```

</details>

<details>
<summary><code>route_vertex_endpoints</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:113](../TurmiteLean/Phase3/RoutingHypergraph.lean#L113). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_vertex_endpoints : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.routeVertexOf T F h (TurmiteLean.Phase2.intervalEnd T F h J).val = J ∧
    TurmiteLean.Phase3.routeVertexOf T F h (TurmiteLean.Phase2.intervalStart T F h J).val = J ∧
      (TurmiteLean.Phase2.intervalStart T F h J).val ≠ (TurmiteLean.Phase2.intervalEnd T F h J).val
```

</details>

<details>
<summary><code>route_edge_incidences</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:119](../TurmiteLean/Phase3/RoutingHypergraph.lean#L119). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_edge_incidences : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (a : TurmiteLean.Phase3.RouteEdge U F),
  TurmiteLean.Phase3.RouteIncidence T F h U
      (TurmiteLean.Phase3.routeVertexOf T F h (TurmiteLean.Phase3.routeEdgeEntry U F a).val) a ∧
    TurmiteLean.Phase3.RouteIncidence T F h U
      (TurmiteLean.Phase3.routeVertexOf T F h (TurmiteLean.Phase3.routeEdgeExit U F a).val) a
```

</details>

<details>
<summary><code>route_adjacent_symm</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:129](../TurmiteLean/Phase3/RoutingHypergraph.lean#L129). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_adjacent_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase3.RouteAdjacent T F h U A B → TurmiteLean.Phase3.RouteAdjacent T F h U B A
```

</details>

<details>
<summary><code>route_adjacent_iff_physical_edge</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:134](../TurmiteLean/Phase3/RoutingHypergraph.lean#L134). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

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

</details>

<details>
<summary><code>route_connected_refl</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:152](../TurmiteLean/Phase3/RoutingHypergraph.lean#L152). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_connected_refl : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.RouteVertex T F h), TurmiteLean.Phase3.RouteConnected T F h U A A
```

</details>

<details>
<summary><code>route_connected_trans</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:154](../TurmiteLean/Phase3/RoutingHypergraph.lean#L154). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_connected_trans : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B C : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase3.RouteConnected T F h U A B →
    TurmiteLean.Phase3.RouteConnected T F h U B C → TurmiteLean.Phase3.RouteConnected T F h U A C
```

</details>

<details>
<summary><code>route_connected_symm</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:161](../TurmiteLean/Phase3/RoutingHypergraph.lean#L161). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_connected_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase3.RouteConnected T F h U A B → TurmiteLean.Phase3.RouteConnected T F h U B A
```

</details>

<details>
<summary><code>route_component_eq_iff</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:176](../TurmiteLean/Phase3/RoutingHypergraph.lean#L176). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_component_eq_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.routeComponent T F h U A = TurmiteLean.Phase3.routeComponent T F h U B ↔
    TurmiteLean.Phase3.RouteConnected T F h U A B
```

</details>

<details>
<summary><code>route_entry_edge_successor</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:181](../TurmiteLean/Phase3/RoutingHypergraph.lean#L181). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_entry_edge_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (p : TurmiteLean.Phase2.EntryPort F),
  TurmiteLean.Phase2.currentSuccessor T F h U (TurmiteLean.Phase3.routeVertexOf T F h p.val) =
    TurmiteLean.Phase3.routeVertexOf T F h ((TurmiteLean.SequentialRepairing.localMatching U F).mate p.val)
```

</details>

<details>
<summary><code>route_physical_edge_native</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:190](../TurmiteLean/Phase3/RoutingHypergraph.lean#L190). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_physical_edge_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (p : TurmiteLean.Phase3.RouteDart F),
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h U (TurmiteLean.Phase3.routeVertexOf T F h p)
    (TurmiteLean.Phase3.routeVertexOf T F h ((TurmiteLean.SequentialRepairing.localMatching U F).mate p))
```

</details>

<details>
<summary><code>route_adjacent_native</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:205](../TurmiteLean/Phase3/RoutingHypergraph.lean#L205). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_adjacent_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase3.RouteAdjacent T F h U A B → TurmiteLean.Phase2.CurrentIntervalOrbit T F h U A B
```

</details>

<details>
<summary><code>route_connected_native</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:210](../TurmiteLean/Phase3/RoutingHypergraph.lean#L210). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_connected_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase3.RouteConnected T F h U A B → TurmiteLean.Phase2.CurrentIntervalOrbit T F h U A B
```

</details>

<details>
<summary><code>route_successor_adjacent</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:218](../TurmiteLean/Phase3/RoutingHypergraph.lean#L218). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_successor_adjacent : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (J : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.RouteAdjacent T F h U J (TurmiteLean.Phase2.currentSuccessor T F h U J)
```

</details>

<details>
<summary><code>route_power_connected</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:222](../TurmiteLean/Phase3/RoutingHypergraph.lean#L222). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_power_connected : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (n : Nat)
  (J : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.RouteConnected T F h U J (TurmiteLean.Phase2.currentIntervalPower T F h U n J)
```

</details>

<details>
<summary><code>route_native_connected</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:228](../TurmiteLean/Phase3/RoutingHypergraph.lean#L228). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_native_connected : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h U A B → TurmiteLean.Phase3.RouteConnected T F h U A B
```

</details>

<details>
<summary><code>route_connected_iff_native</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:236](../TurmiteLean/Phase3/RoutingHypergraph.lean#L236). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_connected_iff_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.RouteConnected T F h U A B ↔ TurmiteLean.Phase2.CurrentIntervalOrbit T F h U A B
```

</details>

<details>
<summary><code>route_to_orbit_class</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:248](../TurmiteLean/Phase3/RoutingHypergraph.lean#L248). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_to_orbit_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (J : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.routeToOrbit T F h U (TurmiteLean.Phase3.routeComponent T F h U J) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J
```

</details>

<details>
<summary><code>orbit_to_route_class</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:251](../TurmiteLean/Phase3/RoutingHypergraph.lean#L251). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.orbit_to_route_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (J : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.orbitToRoute T F h U (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J) =
    TurmiteLean.Phase3.routeComponent T F h U J
```

</details>

<details>
<summary><code>route_orbit_left_inv</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:254](../TurmiteLean/Phase3/RoutingHypergraph.lean#L254). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_orbit_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (C : TurmiteLean.Phase3.RouteComponent T F h U),
  TurmiteLean.Phase3.orbitToRoute T F h U (TurmiteLean.Phase3.routeToOrbit T F h U C) = C
```

</details>

<details>
<summary><code>route_orbit_right_inv</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:259](../TurmiteLean/Phase3/RoutingHypergraph.lean#L259). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_orbit_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U),
  TurmiteLean.Phase3.routeToOrbit T F h U (TurmiteLean.Phase3.orbitToRoute T F h U O) = O
```

</details>

<details>
<summary><code>route_orbit_representative</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:271](../TurmiteLean/Phase3/RoutingHypergraph.lean#L271). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_orbit_representative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (J : TurmiteLean.Phase3.RouteVertex T F h),
  (TurmiteLean.Phase3.routeOrbitBijection T F h U).toFun (TurmiteLean.Phase3.routeComponent T F h U J) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J
```

</details>

<details>
<summary><code>route_affected_native_class</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:280](../TurmiteLean/Phase3/RoutingHypergraph.lean#L280). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_affected_native_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (agree : TurmiteLean.SequentialRepairing.AgreeOutside T U F) (J : TurmiteLean.Phase3.RouteVertex T F h),
  (TurmiteLean.Phase3.routeAffectedBijection T F h U agree).toFun (TurmiteLean.Phase3.routeComponent T F h U J) =
    (TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection T F h U agree).toFun
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J)
```

</details>

<details>
<summary><code>route_affected_representative</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:284](../TurmiteLean/Phase3/RoutingHypergraph.lean#L284). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL core/supporting lemma. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.route_affected_representative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (agree : TurmiteLean.SequentialRepairing.AgreeOutside T U F) (J : TurmiteLean.Phase3.RouteVertex T F h),
  ((TurmiteLean.Phase3.routeAffectedBijection T F h U agree).toFun (TurmiteLean.Phase3.routeComponent T F h U J)).val =
    U.curveComponent (F.global (TurmiteLean.Phase2.intervalEnd T F h J).val)
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.empty_carriers</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:7](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L7). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.empty_carriers : ∀ (T U : TurmiteLean.Configuration),
  (∀ (_p : TurmiteLean.Phase3.RouteDart TurmiteLean.GeometricExamples.empty), False) ∧
    (∀ (_a : TurmiteLean.Phase3.RouteEdge U TurmiteLean.GeometricExamples.empty), False) ∧
      (∀ (_J : TurmiteLean.Phase3.RouteVertex T TurmiteLean.GeometricExamples.empty ⋯), False) ∧
        ∀ (_C : TurmiteLean.Phase3.RouteComponent T TurmiteLean.GeometricExamples.empty ⋯ U), False
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.final_skeleton</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:23](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L23). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.final_skeleton : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F),
  TurmiteLean.SequentialRepairing.fixedSkeleton T F h (F.switchConfiguration T) =
    TurmiteLean.GeometricSkeleton.graph T F h
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.final_route_classification</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:28](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L28). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.final_route_classification : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (A B : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.RouteConnected T F h (F.switchConfiguration T) A B ↔
    (TurmiteLean.GeometricSkeleton.graph T F h).Connected (TurmiteLean.Phase2.intervalEnd T F h A).val
      (TurmiteLean.Phase2.intervalEnd T F h B).val
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.final_route_cardinalities</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:35](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L35). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.final_route_cardinalities : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (n : Nat),
  TurmiteLean.HasCardinality (F.AffectedComponents (F.switchConfiguration T)) n →
    TurmiteLean.HasCardinality (TurmiteLean.Phase3.RouteComponent T F h (F.switchConfiguration T)) n ∧
      TurmiteLean.HasCardinality (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) n
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.singleton_join_counts</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:44](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L44). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.singleton_join_counts : TurmiteLean.HasCardinality
    (TurmiteLean.Phase3.RouteComponent TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.blank))
    1 ∧
  TurmiteLean.HasCardinality
    (TurmiteLean.Phase2.CurrentIntervalOrbitClass TurmiteLean.GeometricExamples.blank
      TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.blank))
    1
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.singleton_split_counts</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:49](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L49). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.singleton_split_counts : TurmiteLean.HasCardinality
    (TurmiteLean.Phase3.RouteComponent TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates
      (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld))
    2 ∧
  TurmiteLean.HasCardinality
    (TurmiteLean.Phase2.CurrentIntervalOrbitClass TurmiteLean.GeometricExamples.sharedOld
      TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
      (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld))
    2
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.singleton_join_connected</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:54](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L54). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.singleton_join_connected : ∀ (i j : Fin 2),
  TurmiteLean.Phase3.RouteConnected TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
    (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.blank)
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i)
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ j)
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.singleton_split_connected_iff</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:60](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L60). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.singleton_split_connected_iff : ∀ (i j : Fin 2),
  TurmiteLean.Phase3.RouteConnected TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates
      (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld)
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i)
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates j) ↔
    i = j
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.physical_loop</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:70](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L70). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.physical_loop : ∀ (i : Fin 2),
  have U := TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld;
  have p := (TurmiteLean.Phase2.SwitchExamples.singleEntry i).val;
  have q := (TurmiteLean.SequentialRepairing.localMatching U TurmiteLean.GeometricExamples.single).mate p;
  p ≠ q ∧
    TurmiteLean.Phase3.routeEdgeOf U TurmiteLean.GeometricExamples.single p =
        TurmiteLean.Phase3.routeEdgeOf U TurmiteLean.GeometricExamples.single q ∧
      TurmiteLean.Phase3.routeVertexOf TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
            TurmiteLean.GeometricExamples.shared_terminates p =
          TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.shared_terminates i ∧
        TurmiteLean.Phase3.routeVertexOf TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
            TurmiteLean.GeometricExamples.shared_terminates q =
          TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.shared_terminates i
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.physical_parallel_edges</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:83](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L83). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.physical_parallel_edges : have U :=
  TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.blank;
have p := (TurmiteLean.Phase2.SwitchExamples.singleEntry 0).val;
have q := (TurmiteLean.Phase2.SwitchExamples.singleEntry 1).val;
TurmiteLean.Phase3.routeEdgeOf U TurmiteLean.GeometricExamples.single p ≠
    TurmiteLean.Phase3.routeEdgeOf U TurmiteLean.GeometricExamples.single q ∧
  TurmiteLean.Phase3.routeVertexOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯ p =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 0 ∧
    TurmiteLean.Phase3.routeVertexOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
          ((TurmiteLean.SequentialRepairing.localMatching U TurmiteLean.GeometricExamples.single).mate p) =
        TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 1 ∧
      TurmiteLean.Phase3.routeVertexOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯ q =
          TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 1 ∧
        TurmiteLean.Phase3.routeVertexOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
            ((TurmiteLean.SequentialRepairing.localMatching U TurmiteLean.GeometricExamples.single).mate q) =
          TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 0
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.parallel_edge_count</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:103](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L103). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.parallel_edge_count : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.RouteEdge
    (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.blank)
    TurmiteLean.GeometricExamples.single)
  2
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.adjacent_empty_routing</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:107](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L107). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.adjacent_empty_routing : TurmiteLean.SegmentExtraction.FirstReturn
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
    (TurmiteLean.Phase2.SwitchExamples.adjEntry 3).val TurmiteLean.GeometricExamples.adjacentEast 0 ∧
  TurmiteLean.Phase3.routeVertexOf TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        TurmiteLean.GeometricExamples.adjacentWest =
      TurmiteLean.Phase2.SwitchExamples.adjInterval 3 ∧
    TurmiteLean.GeometricExamples.adjacentWest ≠ TurmiteLean.GeometricExamples.adjacentEast ∧
      TurmiteLean.Phase3.RouteAdjacent TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
          (TurmiteLean.GeometricExamples.adjacent.switchConfiguration TurmiteLean.GeometricExamples.blank)
          (TurmiteLean.Phase2.SwitchExamples.adjInterval 1) (TurmiteLean.Phase2.SwitchExamples.adjInterval 3) ∧
        TurmiteLean.Phase3.RouteAdjacent TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
          (TurmiteLean.GeometricExamples.adjacent.switchConfiguration TurmiteLean.GeometricExamples.blank)
          (TurmiteLean.Phase2.SwitchExamples.adjInterval 3) (TurmiteLean.Phase2.SwitchExamples.adjInterval 2)
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.separated_connected_iff</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:132](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L132). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.separated_connected_iff : ∀
  (A B : TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯),
  TurmiteLean.Phase3.RouteConnected TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      (TurmiteLean.GeometricExamples.separated.switchConfiguration TurmiteLean.GeometricExamples.blank) A B ↔
    TurmiteLean.ReconstructionExamples.separatedLabel
        (TurmiteLean.Phase2.intervalEnd TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
            A).val =
      TurmiteLean.ReconstructionExamples.separatedLabel
        (TurmiteLean.Phase2.intervalEnd TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
            B).val
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.separated_distinct_components</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:139](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L139). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.separated_distinct_components : TurmiteLean.Phase3.routeComponent
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
    (TurmiteLean.GeometricExamples.separated.switchConfiguration TurmiteLean.GeometricExamples.blank)
    (TurmiteLean.Phase3.RoutingHypergraphExamples.separatedInterval 0) ≠
  TurmiteLean.Phase3.routeComponent TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
    (TurmiteLean.GeometricExamples.separated.switchConfiguration TurmiteLean.GeometricExamples.blank)
    (TurmiteLean.Phase3.RoutingHypergraphExamples.separatedInterval 1)
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.separated_counts</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:150](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L150). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.separated_counts : TurmiteLean.HasCardinality
    (TurmiteLean.Phase3.RouteComponent TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      (TurmiteLean.GeometricExamples.separated.switchConfiguration TurmiteLean.GeometricExamples.blank))
    2 ∧
  TurmiteLean.HasCardinality
    (TurmiteLean.Phase2.CurrentIntervalOrbitClass TurmiteLean.GeometricExamples.blank
      TurmiteLean.GeometricExamples.separated ⋯
      (TurmiteLean.GeometricExamples.separated.switchConfiguration TurmiteLean.GeometricExamples.blank))
    2
```

</details>

<details>
<summary><code>RoutingHypergraphExamples.shared_cell_negative</code></summary>

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:156](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean#L156). D5b.2. Supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1; MECHANISM lines 17851–17877,17880–17898.

Evidence: KERNEL example/helper: inspect exact premises. Hypothesis family: T,F,h,U; physical bridge adds outside-F agreement. The exact quantified binders and implication premises below are the full hypothesis list, including weaker helper cases.

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.shared_cell_negative : have U :=
  TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld;
(TurmiteLean.Phase3.oldVisitArc U TurmiteLean.GeometricExamples.single
        (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val ≠
    (TurmiteLean.Phase3.oldVisitArc U TurmiteLean.GeometricExamples.single
        (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val ∧
  U.arcCell
        (TurmiteLean.Phase3.oldVisitArc U TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val =
      U.arcCell
        (TurmiteLean.Phase3.oldVisitArc U TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val ∧
    ¬TurmiteLean.Phase3.RouteConnected TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates U
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates 0)
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates 1)
```

</details>
