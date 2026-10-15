# D5b.4b — Marked Γ/STAR companion hypergraph

2026-10-14. Core G1–G5 implementation. All five gates and the fresh final audit passed. The tables below are populated from the machine-readable verification outputs. This report is for independent mathematical review; no archival or later-milestone action is authorised.

## 1. Result and hypotheses

The implementation supplies the conditional finite Truchet model approved in D5b.4a: canonical old-curve ownership, the actual Self-only surgery, native Γ pieces, directed companion-site incidence, an independent companion hypergraph, and its component correspondence with the accepted D5b.3 interaction graph. Final interval orbits map **surjectively** to these components and decompose as native orbits of the restricted final permutations within their fibres.

The general parameters are precisely:

```lean
T : Configuration
F : ExchangedCells
h : SegmentExtraction.Terminates T F
γ : Phase3.MarkedOldOrbit T F h
```

`F` already contains the finite duplicate-free cell list. `T` need not be globally finite. No extra termination, nonempty-set, planarity, cyclic-chord, origin, LLRR, chronological-event or geometric-growth assumption has been added. Marking is an explicit element of the existing **old** native quotient. For the attachment-component correspondence and final results, the additional hypothesis is exactly `star : Phase3.Star T F h γ`. The selection is the canonical selection of **all** old Single sites, not an arbitrary partial selection.

G1's owner identities, the G2 restriction/decomposition/order results, the local same-Single-site lemma and companion visit rotation do not assume STAR. STAR is explicitly required for coverage classification, companion visit/site identification and nonempty companion fibres, the component correspondence and G5 transfers. Empty `F` has no element of the marked carrier; the impossibility is proved rather than assumed.

The negative C1 control has explicit STAR, one piece component and two different actual final affected curves. Their images in the piece-component carrier coincide. The general conclusion is containment, with one curve per block only in the proved isolated-piece special case.

## 2. Source modules and definitions

| New source | Role |
|---|---|
| [GammaStar.lean](../TurmiteLean/Phase3/GammaStar.lean) | Old marking, interval/visit/actual-arc ownership, STAR, typed Self/Single sites and canonical physical visit roles |
| [GammaPieces.lean](../TurmiteLean/Phase3/GammaPieces.lean) | Canonical Self selection, actual intermediate configuration, forward/inverse restriction, independent native pieces, intact companions and order independence |
| [CompanionIncidence.lean](../TurmiteLean/Phase3/CompanionIncidence.lean) | Typed companion sites, same-site Γ flanks, actual forward visit/site rotation and physical final routing |
| [CompanionHypergraph.lean](../TurmiteLean/Phase3/CompanionHypergraph.lean) | Typed incidence/walk quotient, physical bipartite correspondence, final transfer, restricted orbit decomposition and isolated fibres |
| [GammaStarExamples.lean](../TurmiteLean/Phase3/GammaStarExamples.lean) | Marked readings of the accepted singleton, adjacent and C1 physical controls; incidence and final negative controls |
| [GammaPhysicalExamples.lean](../TurmiteLean/Phase3/GammaPhysicalExamples.lean) | New three-site physical first-return certificate and its transported two-piece flanking control |

All new project declarations are in `TurmiteLean.Phase3`. [All.lean](../TurmiteLean/Phase3/All.lean) appends only the six authorised imports. [verify_phase3.sh](../scripts/verify_phase3.sh) changes only its audit version comment and selected verifier filename. The new versioned verifier is [verify_D5b4.py](../scripts/phase3/verify_D5b4.py).

### Ownership and STAR

`MarkedOldOrbit T F h` abbreviates `CurrentIntervalOrbitClass T F h T`. For an interval `J`, `ownerOld J` is its old native class. `ownerOldVisit v` is the owner of the independently defined physical incoming interval. `ownerOldArc a` passes through the inverse of the accepted old-visit/actual-old-arc bijection. `old_arc_owner_physical` proves that reconstruction of this owner is exactly `T.arcCurve a.val`.

STAR requires at least one of a cell's two actual old entry arcs to have owner γ. Self means both have owner γ; Single means exactly one does. The equivalence with actual-arc coverage uses the accepted exhaustive two-arc result. At Single sites, `gammaVisit` is the unique γ-owned visit and `companionVisit` its opposite physical visit. Their definitions use old ownership, not component or orientation representatives. Different arcs may share the same owner and cell.

### Actual Self surgery and native pieces

`allFCells F` is obtained from the existing cell-enumeration bijection; coverage and duplicate freedom are proved. `selfSelection γ` filters it by old Self membership. `selfConfiguration γ` is `selectedConfiguration T (selfSelection γ)`. Segment extraction remains on the original full `F` throughout.

The two-label support of a physical Self factor preserves all old owners and fixes every non-γ interval. Product factorisation then proves both successor and predecessor preservation of the γ subtype. Off γ, both rotations agree pointwise with the old rotations. These facts precede the construction of `gammaRestriction` and the independent quotient.

```text
GammaInterval γ = {J : Interval T F h // ownerOld J = γ}
GammaPieceOrbit J K = ∃ m n, gammaPiecePower m J = gammaPiecePower n K
GammaPiece γ = Quotient gammaPieceSetoid
Companion γ = {K : MarkedOldOrbit T F h // K ≠ γ}
```

`gammaPiecePower` iterates the actual restricted Self-configuration successor. It is not a cut-run definition or an incidence-component definition. Its projection agrees with the intermediate full powers. The γ-only full native classes are canonically bijective with Γ pieces. `selfNativeDecomposition` gives the complete native decomposition at the intermediate configuration into `GammaPiece γ ⊕ Companion γ`; non-γ classes remain intact.

The canonical inverse-packaging helper uses a proved unique preimage of a map. It chooses no orientation, starting visit or neighbouring piece. Canonical Self selection can be replaced by any duplicate-free exact enumeration: the permutations agree and the resulting native partitions agree. The theorem does not assert identical chronological join/split events.

The separate [G2 pre-quotient certificate](phase3_D5b4b_evidence/checkpoints/G2_restriction_before_quotient.lean) and its [record](phase3_D5b4b_evidence/checkpoints/G2_restriction_before_quotient.json) preserve the compiling restriction and its inverse verification before quotient construction.

### Companion incidence and direction

`CompanionSite K` contains actual Single sites whose uniquely determined companion is `K`. Under STAR the physical companion-visit/site maps are inverse bijections, and every represented companion has a site.

The independently defined `gammaIncoming x = a_x` and `gammaOutgoing x = b_x` satisfy

```text
π_D(a_x) = π_T(a_x) = b_x.
pieceOf(a_x) = pieceOf(b_x).
```

The proof fixes the **incoming** label under Self end factors because its end cell is Single. It never asserts that the outgoing label is fixed. The two-piece certificate explicitly proves an outgoing Γ label is moved by a Self end factor while the same-site lemma remains valid.

`companionVisitRotation` uses physical forward traversal `v ↦ oldEndVisit(outgoingOld v)`. Its predecessor, both inverse identities, conjugacy on incoming labels, powers and one native orbit are proved. Under STAR, `companionSiteRotation` transports this actual visit bijection to actual companion sites. It has no chosen initial index and acts on sites, not Γ pieces.

The final routing identities are

```text
π_final(a_x) = outgoingOld(k_x),
π_final(outgoingOld(k_x)) = b_(σ_K(x)).
```

`non_gamma_flanks_gamma` uses only the two endpoint opposite-visit γ-ownership equalities; non-γ ownership is not needed for that local implication. `star_non_gamma_flanks` derives those premises from STAR and non-γ ownership. The two flanks of an entire companion interval can lie on different Γ pieces.

### Independent hypergraph and component theorem

Vertices are Γ pieces, hyperedges are companion identities, and darts are `Σ K, CompanionSite K`. A dart maps to its actual site's piece and its actual companion. `PieceAdjacent P Q` requires two actual site witnesses on one companion. `PieceConnected` is the inductively defined reflexive finite-walk relation, and `PieceComponent` its quotient. These definitions contain no final native-orbit relation.

The Single selection is another filter of the same canonical full-F enumeration, with exact membership proved. Self sites are already repaired and are absent from this remaining selection. The intermediate native decomposition supplies the disjoint piece/companion vertex carrier. A separate dart bijection preserves each physical Single-site identity and its Bool first/second-arc label; Bool is not globally equated with the Γ/companion role.

`single_site_base_pair` proves the actual two endpoints are the site's Γ piece and companion, in the appropriate physical order. `attachment_bipartite_site_iff` identifies the accepted physical selected-site adjacency with the independently defined bipartite incidence relation. Hyperedge walks expand into two site edges; physical walks contract to a unique piece component. Every companion has an incident site under STAR, so every interaction component contains a piece.

`companionPieceComponent` selects a **uniquely determined component**, proved the same at every site of that companion. It does not map a companion to a chosen neighbouring piece. This is essential for the independent non-unary control. The proved inverse component maps package

```text
pieceSiteComponentBijection :
  Bijection (InteractionComponent T F h U_D SingleSelection) (PieceComponent γ).
```

Isolated pieces remain reflexive components. Repeated darts, unary incidence and distinct companions with identical supports remain distinct typed data.

### Final transfer and restricted native decomposition

`attachment_toggle_value` proves evaluation of the actual physical singleton switch. `attachment_toggles_value` proves that a cell in a duplicate-free list is switched exactly once. STAR's disjoint exhaustive Self/Single classification then proves the configuration equality

```text
selectedConfiguration (selfConfiguration γ) (singleSelection γ)
  = F.switchConfiguration T.
```

This equality is proved, not an input structure field. The physical switch is the archived tile switch; the finite duplicate-free partition ensures no double toggle. Outside-F agreement of full surgery is the existing `F.unchanged_off_set T` theorem.

`pieceBlock J` is the image of D5b.3's actual intermediate interaction block through `pieceSiteComponentBijection`. Existing successor, inverse, power and native-containment theorems transfer to it through the configuration equality. `finalToPieceComponent` is a quotient lift of this block assignment; its representative identity and surjectivity are proved.

`PieceFibre κ = {J // pieceBlock J = κ}` is explicitly bijective with the accepted `InteractionFibre` at the inverse component. `pieceRestriction κ` uses the actual **final** successor and predecessor, with subtype preservation and both inverse fields proved. `piece_restriction_transfer` and its inverse counterpart identify it with the accepted restriction.

```text
PieceRestrictedOrbit κ J K =
  ∃ m n, pieceRestrictedPower κ m J = pieceRestrictedPower κ n K
PieceOrbitSum = Σ κ : PieceComponent γ, PieceRestrictedOrbitClass κ
pieceOrbitDecomposition : Bijection FinalNativeOrbitClass PieceOrbitSum
```

The within-fibre relation is defined by iterating the actual restricted final bijection. Its equivalence laws and projection to full final native equivalence are proved afterwards. The dependent-sum maps have explicit inverse proofs and a representative theorem. `interactionPieceOrbitSumBijection` relates the accepted and new sums using representative-preserving quotient lifts; `piece_decomposition_transfer` verifies agreement with D5b.3's existing decomposition after configuration transport. This avoids a second geometric reconstruction proof.

`affectedCurveToPieceComponent` and `pieceAffectedCurveDecomposition` compose with the existing current reconstruction bijection, using derived outside-F agreement. They concern actual affected curve identities; curves avoiding F remain outside these carriers.

For a piece with no Single-site incidence, no selected physical endpoint lies in its intermediate native class. Remaining factors fix its labels; its final powers equal the intermediate powers. Incidence-walk isolation and the existing native-containment theorem exclude incoming mergers. `isolated_piece_unique_final_fibre` and `isolated_piece_unique_affected_fibre` prove that the **entire component fibre** consists of exactly one final native class and one actual affected curve, respectively. No assertion of one curve per component is made for components with attachments.

## 3. Correspondence and exact theorem inventory

The following crosswalk uses D5b.4a's candidate IDs, which are distinct from the implementation gate names G1–G5. All listed new results are kernel verified; the five gates and the fresh final audit passed. The complete quantified types, including every helper and generated constant, are preserved in the linked inventories; the new mathematical hypotheses are stated below rather than inferred from names.

| D5b.4a candidate | Principal new declarations | Parameters beyond T,F,h and the stated carriers |
|---|---|---|
| A1 | `old_arc_owner_physical`, `owner_old_arc_at_visit` | Actual arc or visit; no STAR |
| A2 | `star_iff_arc_coverage` | Explicit γ; equivalence, no assumed STAR |
| A3 | `star_site_classification`, `single_iff_not_self`, canonical visit-role lemmas | γ, explicit STAR for exhaustive classification; typed Single site for local roles |
| A4 | `no_marked_old_orbit_of_empty` | γ and `F.cells = []` imply False |
| G1 | `self_owner_successor`, `self_owner_predecessor`, `self_gamma_preserved`, `self_gamma_inverse_preserved`, `self_non_gamma_rotation_unchanged`, `self_non_gamma_inverse_unchanged` | γ; non-γ premise only for the unchanged non-γ rotation laws; no STAR |
| G2 | `gammaRestriction`, inverse laws, `gamma_piece_power_val`, `gamma_piece_native_iff`, `gammaPieceFullOrbitBijection`, `gamma_full_no_mixing` | γ and corresponding interval/class carriers; no STAR |
| G3 | `selfNativeDecomposition`, classifier inverse/injectivity and companion-class lemmas | γ; no STAR |
| G4 | `self_order_perm`, `self_permutation_order_independent`, `self_order_native_iff`, `gamma_piece_order_partition` | γ and duplicate-free `SiteSelection A` with exact Self membership; no STAR |
| C1 | `companionVisitSiteBijection`, `companion_site_nonempty`, `star_other_visit_gamma` | γ, explicit STAR, actual companion; local ownership premise for the latter |
| C2 | `single_site_successor`, `single_site_flanks_same_piece`, `site_piece_outgoing` | γ and typed Single site; no global STAR |
| C3 | `companionVisitRotation`, its inverse laws, `companion_visit_one_orbit`, `companionSiteRotation`, `companion_site_rotation_visit` | γ and companion; STAR for site transport only |
| C4 | `companion_attachment_routing` | γ, explicit STAR, companion and typed companion site |
| C5 | `non_gamma_flanks_gamma`, `star_non_gamma_flanks` | Two local opposite-visit ownership premises for the first; STAR and non-γ owner for the corollary |
| H1 | `attachmentVertexBijection`, `attachmentDartBijection`, `single_site_base_pair`, `attachment_bipartite_site_iff`, `site_connected_piece_iff`, `pieceSiteComponentBijection` | γ; explicit STAR for the component theorem; canonical all-Single selection throughout |
| H2 | `self_then_single_configuration`, `piece_block_successor`, `piece_block_predecessor`, `piece_block_power`, `piece_block_native`, `piece_fibre_iff`, restriction transfer laws | γ, explicit STAR; native premise for the native-containment law |
| H3 | `final_to_piece_surjective`, `pieceRestriction`, `pieceRestrictedSetoid`, `pieceOrbitDecomposition`, `interactionPieceOrbitSumBijection`, `piece_decomposition_transfer`, `affected_curve_to_piece_surjective`, `pieceAffectedCurveDecomposition` | γ, explicit STAR; the restricted carriers supply fibre membership, not orbit membership |
| H4 | `isolated_piece_successor`, `isolated_piece_final_native`, `isolated_piece_one_final_orbit`, `isolated_piece_one_affected_curve`, `isolated_piece_unique_final_fibre`, `isolated_piece_unique_affected_fibre` | γ, STAR, piece P, `∀ x : SingleSite, sitePiece x ≠ P`; representative membership only in the local successor/native forms |

`HasCardinality` results are certified by actual repository `Bijection` objects to `Fin n`. Custom axioms or unproved structure fields are not used. Noncomputable definitions and classical case analysis stay within the established trust boundary.

Exact inventories and crosswalk:

- [All new named declarations and source locations](phase3_D5b4b_evidence/final/D5b4b_declarations.json).
- [Every new theorem's exact quantified type](phase3_D5b4b_evidence/final/D5b4b_theorem_statements.txt).
- [Every named declaration's exact type](phase3_D5b4b_evidence/final/D5b4b_declaration_statements.txt).
- [All new constant types, including generated auxiliaries](phase3_D5b4b_evidence/final/D5b4b_all_constant_statements.txt).
- [Transitive kernel foundations for every new constant](phase3_D5b4b_evidence/final/D5b4b_kernel_audit.txt).
- [Per-theorem candidate/family mapping and exact types](phase3_D5b4b_evidence/theorem_crosswalk.json).

The per-theorem crosswalk marks auxiliary lemmas as supporting their candidate family, not as separate manuscript assertions. It also distinguishes concrete physical certificates from generic finite classification helpers.

## 4. Physical controls and remaining calculations

| Control | Kernel evidence and conclusion |
|---|---|
| Empty exchanged set | `empty_no_marking`: no explicit marked old class exists |
| Blank singleton | Both old markings satisfy STAR and are Single; actual unary incidence and fixed site rotation |
| Shared-old singleton | Two distinct actual old γ arcs; Self-only repair gives two isolated Γ pieces/components; each supports one final orbit; two different physical final curves meet the same cell |
| Marked C1 | Old class independently certified; STAR and all-Single; one Γ piece, one companion, two different site darts, physical two-site rotation; one hypergraph component and two actual final curves; native and physical surjections are not injective |
| Adjacent cells | Positive and negative old markings independently certified; empty interval retained in the same-site theorem; two different companions have identical incidence supports |
| Three-site direction frame | All 12 actual first returns kernel checked, termination derived, extracted S proved; STAR and actual old classifications proved; forward site order 0→1→2→0 differs from its inverse; exactly three actual final curves |
| Two-piece flanking frame | Actual first returns and matching transported by proved outside-F equality; old and Self-only successor tables derived from physical pairings; STAR and exact Self selection; a companion interval's Γ flanks occupy different pieces; one companion has genuinely non-unary incidence; a Self end factor moves an outgoing Γ label |

The three-site frame is `F=[(0,0),(0,1),(0,2)]`, with the old blank configuration switched at `(-1,0),(-1,1),(1,1),(1,2)`. Its first-return lengths in N/E/S/W order are `[0,7,7,2]`, `[0,2,0,2]`, `[7,2,0,7]`. The independently computed extracted matching is proved from those returns, not supplied as an assumed finite table. The old label successor is `[4,3,0,5,2,1]`; the final successor is `[3,4,5,0,1,2]`. Every finite classification helper's table premises are discharged by physical successor proofs in these concrete certificates.

The two-piece frame additionally switches the last two exchanged cells before surgery. The transported old successor is `[4,3,5,0,1,2]`. Its γ-owned labels are `{0,1,3,4}`, companion labels `{2,5}`, and the Self-only configuration has γ pieces `{0,3}` and `{1,4}`. For companion interval I₅ the physical flanks are I₃ and I₁, hence on different pieces. The same-site in/out lemma remains true.

The optional two-Self-site split-then-join control has **not** been promoted to a new kernel certificate. It remains the approved D5b.4a paper derivation and finite calculation. Certifying it would require a further transported C1 old/intermediate/final classification; it is unnecessary for the completed core and was left outside the mandatory work. The optional q count, compressed Γ slot permutation and first-positive-return orbit compression are not implemented.

The [physical-control audit](phase3_D5b4b_evidence/final/physical_example_results.json) lists checkpoint-specific actual certificates separately from all example theorems, which include generic supporting lemmas. No finite calculation is labelled a kernel certificate without a compiled theorem and audited dependencies.

## 5. Verification gates

| Checkpoint | Status | Cumulative new names | New theorems | New kernel records | Combined records | Main / archived commands |
|---|---|---:|---:|---:|---:|---:|
| [G1](phase3_D5b4b_evidence/gates/G1/verification_summary.json) | PASS | 64 | 47 | 71 | 2586 | 20 / 59 |
| [G2](phase3_D5b4b_evidence/gates/G2/verification_summary.json) | PASS | 156 | 116 | 187 | 2702 | 21 / 59 |
| [G3](phase3_D5b4b_evidence/gates/G3/verification_summary.json) | PASS | 303 | 203 | 368 | 2883 | 23 / 59 |
| [G4](phase3_D5b4b_evidence/gates/G4/verification_summary.json) | PASS | 379 | 245 | 474 | 2989 | 24 / 59 |
| [G5](phase3_D5b4b_evidence/gates/G5/verification_summary.json) | PASS | 450 | 295 | 576 | 3091 | 24 / 59 |
| [Final](phase3_D5b4b_evidence/final/verification_summary.json) | PASS | 450 | 295 | 576 | 3,091 | 24 / 59 |



The completed Phase III inventory contains **747 named declarations (490 theorems) and 977 kernel records**. D5b.4b adds **450 names (295 theorems), 126 generated auxiliaries and 576 records**; the combined project audit has **3,091 records**. The final audit summary SHA-256 is `cffb5e86e501a26463ca9433d06443d1ed8b455a651cff9d36920fa117be3838`; the new verifier SHA-256 is `c858ef96913e966258287034b45c109f3ef9acca95636d5325fc3e5d84a083be`. Each of the 24 main commands and 59 independent archived commands returned zero. Full project and aggregate builds passed.

The new verifier refuses to overwrite an output destination. Each gate compiles every authorised nested module and aggregate, builds the project, enumerates all named and generated constants, records their exact types and transitive kernel dependencies, compares every accepted type/record individually, recursively scans for proof escapes, and checks whitespace without staging. Each gate independently runs the archived read-only audit with its 59 commands. Previous writer wrappers are not run.

All generated constants are required to belong to a new declared Phase III family. The audit rejects additions under accepted declarations, including lazy equation lemmas from archived definitions, and rejects additions in frozen project namespaces. The complete non-Phase-III projection must equal the frozen 2,114-record inventory. The permitted foundations remain exactly `propext`, `Classical.choice`, `Quot.sound`; no library packages have been added.

G2's restriction-before-quotient checkpoint is retained separately. Every subsequent gate compares preceding gate types and dependency records individually. Gate outputs are historical records and remain unchanged as later source extends the modules. The final audit checks the completed source snapshot into a fresh location and compares the passed G5 inventory.

## 6. Preservation and Git

The starting branch is `phase3-D5-attachments-spec`, and HEAD remains `e6121550c13ce1729e5210407831416f4d57f4ba`. No staging, commit, tag, merge, rebase, reset, cleanup or push has been performed.

| Preserved item | Required baseline |
|---|---|
| Committed archive contents | All 871 blobs byte-identical |
| Accepted non-ignored input files | 1,249 frozen hashes, with only the two narrowly authorised updates |
| Old A–C2 | 738 signatures and 1,552 dependency records individually unchanged |
| Phase II | 466 named declarations, 562 additional constant statement checks and complete 2,114-record non-Phase-III projection unchanged |
| Accepted D5b.1–D5b.3 | 297 named declarations, 195 theorems and 401 type/dependency records individually unchanged |
| Approved D5b.4a specification | SHA-256 `4ada018ad3920c8c992cf38cd996e78ae02b1e1d7290fadae0b3db98cb90bb7f` |
| Approved D5b.4a implementation plan | SHA-256 `d4d1788346dc706a02cec5f100f973b2a4e149e1522d65e5a5d49391932068eb` |
| Index | SHA-256 `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4` |
| Protected reference input hashes | Six read-only reference hashes unchanged; no reference-tree command with write effects was run |

The exact [preservation manifest](phase3_D5b4b_evidence/preservation_manifest.json) contains all accepted hashes and the original bytes of the two authorised update files. Final [authorised-update results](phase3_D5b4b_evidence/final/authorised_update_results.json) record exact before/after hashes and the permitted transformations. No accepted mathematical source, previous verifier, report or historical evidence was edited.

| Annotated archival tag | Preserved tag object | Preserved target commit |
|---|---|---|
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |

The [completion checks](phase3_D5b4b_evidence/completion_checks.json) independently confirm preservation of every gate output, the final source snapshot, all archived blobs, HEAD, tags, index and the authorised new-file scope.

The accepted Phase III work remains intentionally untracked, alongside the new D5b.4b deliverables. Tracked and staged diffs remain empty. A clean untracked status is neither expected nor manufactured.

## 7. Deviations and review boundary

There is no mathematical obstruction, silently strengthened hypothesis or reformulated core conclusion. Helper names differ from the schematic D5b.4a interfaces and are recorded in the crosswalk. G2 order independence is stated as equality of actual permutations and equality of native partitions for complete duplicate-free Self selections. G5 additionally records direct transfer between the two independently constructed restricted native sums.

The additional `GammaPhysicalExamples.lean` module keeps the new physical first-return certificates separate from marked adaptations of previously accepted controls. The optional two-Self-site control and q formula remain uncertified, as explicitly permitted by the implementation prompt; they are not needed as assumptions by any core result.

The approved D5b.4a documents remain historical specifications and were not rewritten to claim implementation. Prior kernel results are dependencies reproduced by preservation audits; the new crosswalk and inventories identify the newly verified claims.

External mathematical review should examine the old physical ownership bridge, restriction before quotient, the incoming-only fixed-label argument, forward companion-site direction, component-level contraction without neighbour selection, and independent native quotients in the final fibres. The C1 and two-piece controls rule out the rejected stronger claims.

Work stops at D5b.4b. Γ slot action/compression needs separate authorisation. D5b.5 geometric support/box retention and growth need their own specification and proofs. Planar/Jordan/chord assertions need a separately stated topology interface; LLRR marking, reachability, Born/Lost/origin selection, parity and scaling need dynamical bridges. None has been inferred from termination, STAR or connectivity here.


## 8. Exact core signatures from the final kernel audit

These are the actual elaborated types, including every quantified hypothesis. Full auxiliary and control types appear in the complete inventories and per-theorem crosswalk linked in §3.

```lean
TurmiteLean.Phase3.old_arc_owner_physical : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (a : TurmiteLean.Phase3.OldArcInF T F),
  ((TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection T F h T ⋯).toFun
        (TurmiteLean.Phase3.ownerOldArc T F h a)).val =
    T.arcCurve a.val
```

```lean
TurmiteLean.Phase3.star_iff_arc_coverage : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ ↔
    ∀ (x : F.CellIn), ∃ a, T.arcCell a.val = x.val ∧ TurmiteLean.Phase3.ownerOldArc T F h a = γ
```

```lean
TurmiteLean.Phase3.star_site_classification : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (x : F.CellIn),
      (TurmiteLean.Phase3.SelfPredicate T F h γ x ∨ TurmiteLean.Phase3.SinglePredicate T F h γ x) ∧
        ¬(TurmiteLean.Phase3.SelfPredicate T F h γ x ∧ TurmiteLean.Phase3.SinglePredicate T F h γ x)
```

```lean
TurmiteLean.Phase3.self_gamma_preserved : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h
        (TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J) =
      γ ↔
    TurmiteLean.Phase3.ownerOld T F h J = γ
```

```lean
TurmiteLean.Phase3.self_gamma_inverse_preserved : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h
        (TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J) =
      γ ↔
    TurmiteLean.Phase3.ownerOld T F h J = γ
```

```lean
TurmiteLean.Phase3.self_non_gamma_rotation_unchanged : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h J ≠ γ →
    TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J =
      TurmiteLean.Phase2.currentSuccessor T F h T J
```

```lean
TurmiteLean.Phase3.gammaPieceFullOrbitBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        TurmiteLean.Bijection (TurmiteLean.Phase3.GammaPiece T F h γ) (TurmiteLean.Phase3.GammaFullOrbit T F h γ)
```

```lean
TurmiteLean.Phase3.selfNativeDecomposition : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        TurmiteLean.Bijection
          (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (TurmiteLean.Phase3.selfConfiguration T F h γ))
          (TurmiteLean.Phase3.GammaPiece T F h γ ⊕ TurmiteLean.Phase3.Companion T F h γ)
```

```lean
TurmiteLean.Phase3.gamma_piece_order_partition : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (A : TurmiteLean.Phase3.SiteSelection F),
  (∀ (x : F.CellIn), x ∈ A.sites ↔ TurmiteLean.Phase3.SelfPredicate T F h γ x) →
    ∀ (J K : TurmiteLean.Phase3.GammaInterval T F h γ),
      TurmiteLean.Phase3.pieceOf T F h γ J = TurmiteLean.Phase3.pieceOf T F h γ K ↔
        TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selectedConfiguration T A) J.val K.val
```

```lean
TurmiteLean.Phase3.companion_site_nonempty : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ → ∀ (K : TurmiteLean.Phase3.Companion T F h γ), ∃ _x, True
```

```lean
TurmiteLean.Phase3.single_site_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  (TurmiteLean.Phase3.gammaRestriction T F h γ).toFun (TurmiteLean.Phase3.gammaIncoming T F h γ x) =
    TurmiteLean.Phase3.gammaOutgoing T F h γ x
```

```lean
TurmiteLean.Phase3.single_site_flanks_same_piece : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase3.pieceOf T F h γ (TurmiteLean.Phase3.gammaIncoming T F h γ x) =
    TurmiteLean.Phase3.pieceOf T F h γ (TurmiteLean.Phase3.gammaOutgoing T F h γ x)
```

```lean
TurmiteLean.Phase3.companion_visit_one_orbit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (K : TurmiteLean.Phase3.Companion T F h γ) (v w : TurmiteLean.Phase3.CompanionVisit T F h γ K),
  TurmiteLean.Phase3.CompanionVisitOrbit T F h γ K v w
```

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

```lean
TurmiteLean.Phase3.self_then_single_configuration : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    TurmiteLean.Phase3.selectedConfiguration (TurmiteLean.Phase3.selfConfiguration T F h γ)
        (TurmiteLean.Phase3.singleSelection T F h γ) =
      F.switchConfiguration T
```

```lean
TurmiteLean.Phase3.final_to_piece_surjective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ),
  ∃ O, TurmiteLean.Phase3.finalToPieceComponent T F h γ star O = C
```

```lean
TurmiteLean.Phase3.piece_block_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.pieceBlock T F h γ star (TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J) =
    TurmiteLean.Phase3.pieceBlock T F h γ star J
```

```lean
TurmiteLean.Phase3.piece_block_predecessor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.pieceBlock T F h γ star (TurmiteLean.Phase2.currentPredecessor T F h (F.switchConfiguration T) J) =
    TurmiteLean.Phase3.pieceBlock T F h γ star J
```

```lean
TurmiteLean.Phase3.pieceRestriction : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        (star : TurmiteLean.Phase3.Star T F h γ) →
          (C : TurmiteLean.Phase3.PieceComponent T F h γ) →
            TurmiteLean.Bijection (TurmiteLean.Phase3.PieceFibre T F h γ star C)
              (TurmiteLean.Phase3.PieceFibre T F h γ star C)
```

```lean
TurmiteLean.Phase3.PieceRestrictedOrbit : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        (star : TurmiteLean.Phase3.Star T F h γ) →
          (C : TurmiteLean.Phase3.PieceComponent T F h γ) →
            TurmiteLean.Phase3.PieceFibre T F h γ star C → TurmiteLean.Phase3.PieceFibre T F h γ star C → Prop
```

```lean
TurmiteLean.Phase3.pieceOrbitDecomposition : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        (star : TurmiteLean.Phase3.Star T F h γ) →
          TurmiteLean.Bijection (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T))
            (TurmiteLean.Phase3.PieceOrbitSum T F h γ star)
```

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

```lean
TurmiteLean.Phase3.affected_curve_to_piece_surjective : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (C : TurmiteLean.Phase3.PieceComponent T F h γ),
  ∃ A, TurmiteLean.Phase3.affectedCurveToPieceComponent T F h γ star A = C
```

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
