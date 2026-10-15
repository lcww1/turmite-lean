# Phase III D5b.3 — Interaction blocks and factor-wise invariance

D5b.3 proves approved D5a N5–N7 on the fixed full-F interval carrier. The selected-site graph is independently defined on base native classes. Its blocks are invariant under the base permutation, every selected physical end factor, their actual chronological product and inverses. Final native classes map surjectively onto these blocks, and are bijective with the dependent sum of native orbit classes of the restricted permutations. The finest common factor-invariant partition theorem is kernel proved.

The D5a C1 interval-permutation certificate has also been promoted from a computed/paper example to a kernel-verified physical Truchet certificate: eight actual first returns, derived termination, the extracted matching, both successor tables, physical factors, parallel site edges, one interaction block, two final native orbits and two actual final affected curves. The final-orbit-to-block map is explicitly not injective in that example.

## 1. Deliverables and immutable inputs

New sources are [InteractionBlocks.lean](../TurmiteLean/Phase3/InteractionBlocks.lean) and [InteractionBlocksExamples.lean](../TurmiteLean/Phase3/InteractionBlocksExamples.lean). No generic incidence framework or additional package was necessary. The [Phase III aggregate](../TurmiteLean/Phase3/All.lean) appends only these two imports. The new versioned [verify_D5b3.py](../scripts/phase3/verify_D5b3.py) is selected by the updated [verify_phase3.sh](../scripts/verify_phase3.sh).

The aggregate imports and wrapper selection/comment are the only changes to pre-existing files, explicitly authorised by the D5b.3 prompt. Their original bytes, hashes and exact permitted transformations are recorded in [preservation_manifest.json](phase3_D5b3_evidence/preservation_manifest.json). All 871 committed files, both D5a documents, the D5b.1/D5b.2 mathematical modules, reports and historical evidence remain byte-identical. Earlier verifier files and the existing kernel audit probe remain unchanged.

Preflight recorded 1,076 existing committed or approved untracked project files. It confirmed branch `phase3-D5-attachments-spec`, HEAD `e6121550c13ce1729e5210407831416f4d57f4ba`, both annotated tag objects/targets, unchanged index and tracked/staged diffs, and the 205 expected approved untracked files. Ignored build outputs remain disposable within this project. The existing Phase III audit ran before source edits:

```sh
sh scripts/verify_phase3.sh --out .lake/phase3_D5b2/D5b3_preflight_audit
```

This was the then-current D5b.2 verifier. All 16 commands and its nested 59-command archived read-only audit passed, preserving 144 Phase III names, 168 Phase III records and 2,282 combined records. Historical writer wrappers and historical output destinations were not used.

## 2. Exact carriers and independent incidence

Fix arbitrary `T : Configuration`, `F : ExchangedCells`, `h : SegmentExtraction.Terminates T F`, arbitrary base `U : Configuration`, and `A : SiteSelection F`. F is the existing finite duplicate-free exchange list. A contains a finite list of `F.CellIn` values and a duplicate-free proof. Thus each site carries its exact physical F-cell identity; selection membership is not a pair of endpoint labels.

The interval carrier is always `I = Phase2.Interval T F h`, using the old extracted S matching. Define `π₀ = currentSuccessor T F h U` and `τ_x = intervalEndSwitch T F h x`. The construction never re-extracts a partial-F carrier.

| Definition | Exact role |
|---|---|
| `SiteSelection F` | List `sites : List F.CellIn` and proof `sites.Nodup` |
| `SelectedSite A` | `{x : F.CellIn // x ∈ A.sites}`; distinct selected cells remain distinct edges |
| `SiteDart A` | `SelectedSite A × Bool`; false/true name the two physical entry-end incidences |
| `siteInterval T F h x false/true` | `intervalOfEntry` at `cellFirstEntry` / `cellSecondEntry`; these two intervals are proved distinct |
| `InteractionVertex T F h U` | Every native base `CurrentIntervalOrbitClass T F h U`, including classes untouched by A |
| `siteVertexOf (x,b)` | The base native class of the corresponding physical interval |
| `siteEdgeOf (x,b)` | The selected physical site x |
| `SiteIncidence O x` | Existence of a Bool dart at x whose base vertex is O |

The two darts remain distinct even when their base classes agree, giving a loop. Different sites remain different edges when their endpoint classes agree, giving parallel site edges. There is no deduplication by cells' endpoint pairs, component labels, shared midpoints or interval lengths. A zero-length interval retains its original identity.

`SiteAdjacent O P` is witnessed by a selected site x whose two incidence classes are O,P in either order. `SiteConnected` is its independent finite-walk closure, with reflexive and append-edge constructors. Its symmetry and transitivity are proved by walk induction. Neither the final configuration, final successor nor final native orbit relation occurs in these definitions.

`InteractionComponent` is the quotient of all base vertices by those walks. `blockOf J` is the interaction component of J's base class. The independently proved `block_eq_iff` relates block equality to finite-walk connectivity; connectivity is not defined as block equality. All carriers are finite from the existing finite interval/native-class library and the selected-site list. Reflexive walks retain isolated vertices even when A is empty.

## 3. N5 — Individual factors, products and inverses

The physical first and second entry ends at x are transposed by τ_x. `site_factor_first`, `site_factor_second` and `site_factor_support` derive the exact two-label support from the archived D4b entry-switch theorems. They introduce no assumed support or block-preservation property.

`interaction_base_invariant` proves `blockOf(π₀ J)=blockOf J`, because a successor has the same independent native base class. `interaction_factor_invariant` proves `blockOf(τ_x J)=blockOf J` for each `x : SelectedSite A`: outside its two physical labels the factor is identity; on those labels its selected-site edge is a one-step walk. `interaction_base_inverse_invariant` and `interaction_factor_inverse_invariant` establish preservation by the corresponding inverse maps.

`toggleSites U xs` performs actual chronological physical tile toggles in the supplied list, and `selectedConfiguration U A` uses A.sites. `selected_successor_factorisation` proves, for every list of F-cells:

```text
π_toggleSites(U,xs)(J) = π_U(endSwitchProduct(xs.map val)(J)).
```

The proof inducts over actual toggles and reuses the archived `current_switch_right`; it does not assume a factorisation field. `interaction_product_invariant` handles a product whose selected cells are members of A. Combining it with base invariance derives `interaction_final_invariant`. `interaction_inverse_invariant` follows from the actual current permutation's inverse law. Natural iterate invariance then proves `interaction_native_containment`: two intervals in one final native class have the same block.

Order independence reuses the proved **end-family** `end_product_perm`. `selected_permutation_order_independent`, `selected_inverse_order_independent` and `selected_bijection_order_independent` prove equality of the final permutation and inverse for permuted selected lists. `site_adjacent_perm` transports physical site witnesses, and finite-walk induction proves `interaction_blocks_order_independent` as equivalence of the two block partitions on I. Quotients for different list orders are not silently identified as identical types. No mixed end/start commutation claim is used.

## 4. N6 — Surjection and restricted-orbit decomposition

`nativeToInteraction` is a quotient lift of `blockOf`. Its well-definedness is the already proved final native containment theorem. `native_to_interaction_class` records the representative identity. Double quotient induction proves that every interaction component has an interval representative, so `native_to_interaction_surjective` follows by taking that interval's final native class. No arbitrary component representative or cardinality argument is used to define the map, and no injectivity theorem is claimed.

For `κ : InteractionComponent`, `InteractionFibre κ = {J : I // blockOf J = κ}`. `interactionRestriction κ` restricts the actual final successor and predecessor using the proved forward/inverse preservation laws. Both inverse identities are explicit kernel theorems.

`restrictedPower` iterates that restricted permutation. `RestrictedOrbit` is independently defined by common forward restricted iterates, not by a supplied final class or block connectivity. `restricted_power_val` proves that its projected powers equal the full current powers; subtype extensionality proves `restricted_orbit_iff_native`. The resulting equivalence relation supplies `RestrictedOrbitClass κ`.

`InteractionOrbitSum` is the dependent disjoint union `Sigma (fun κ => RestrictedOrbitClass κ)`. The forward representative map sends J to its actual block together with the restricted orbit of J in that fibre. Final-native well-definedness first proves equal blocks, then relates their restricted representatives; `interaction_orbit_rep_at` performs the necessary dependent transport. The inverse quotient lift projects any restricted representative to its final native class. Quotient induction proves both inverse identities, packaged as:

```text
interactionOrbitDecomposition :
  Bijection (CurrentIntervalOrbitClass T F h (selectedConfiguration U A))
    (Sigma (fun κ => RestrictedOrbitClass T F h U A κ)).
```

`interaction_decomposition_representative` gives the exact representative identity. This is a decomposition into **orbits within blocks**, not a bijection between final orbits and blocks themselves. Nonempty fibres are a consequence of represented quotient components; empty F requires no phantom component or distinguished curve.

## 5. N7 — Finest common invariant partition

For an arbitrary `ρ : Setoid I`, the hypotheses are explicitly:

```text
∀ J, ρ.r J (π₀ J)
∀ x : SelectedSite A, ∀ J, ρ.r J (τ_x J).
```

They assert that every block is fixed setwise by each individual generator. They do not merely assert that an equivalence relation is preserved as an automorphism. `invariant_relation_base_power` and `invariant_relation_base_native` extend the first hypothesis over common-forward base iterates. `interaction_connected_least` then follows each physical selected-site walk, relates its endpoint intervals by the factor hypothesis, and transfers representatives within base native classes.

`interaction_finest_common_invariant` concludes that equal interaction blocks imply ρ-related intervals. `interaction_invariant_partition_iff` proves the converse characterisation as well. Thus every other common factor-invariant equivalence is coarser than the independently generated interaction partition. The indiscrete partition is coarser, not finer.

`invariant_relation_from_endpoint_pairs` derives full factor-wise ρ-invariance from the two actual endpoint labels at each selected site. `interaction_least_generated_relation` therefore also states the least equivalence generated by base-native equivalence and selected physical endpoint pairs. This is a theorem about the independent graph; no desired invariance or minimality conclusion is a structure field.

The C1 tables show why invariance under the final product alone is insufficient: the final orbit partition has two classes, while τ_X sends I₀ to I₁, which are in different final classes. Those statements follow directly from the proved `c1_factor_tables` and `c1_final_orbits`. The interaction partition must join these labels because it is invariant under τ_X individually.

## 6. Exact hypotheses and theorem correspondence

The main results need only arbitrary T,F,h,U and duplicate-free physical selection A. They do not require outside-F agreement, nonempty F/A, positive interval length, global finite support, planarity, Γ/STAR or LLRR dynamics. Actual-curve tests use the frozen current reconstruction/surgery bridge with separately proved outside-F agreement.

| D5a claim | Principal new declarations | Additional quantified inputs |
|---|---|---|
| N5 base/factor invariance | `interaction_base_invariant`, `interaction_base_inverse_invariant`, `interaction_factor_invariant`, `interaction_factor_inverse_invariant` | J; selected site x for factor statements |
| N5 physical product | `selected_successor_factorisation`, `interaction_product_invariant`, `interaction_final_invariant`, `interaction_inverse_invariant` | Arbitrary F-cell list for factorisation; membership in A for product preservation; J |
| N5 order independence | `selected_bijection_order_independent`, `interaction_blocks_order_independent` | Second selection B and `A.sites.Perm B.sites`; J,K for partition comparison |
| N6 containment/map | `interaction_native_containment`, `native_to_interaction_class`, `native_to_interaction_surjective` | Final native witnesses, J or κ as appropriate |
| N6 restriction | `interactionRestriction`, `interaction_restriction_left_inv`, `interaction_restriction_right_inv` | κ and a fibre element |
| N6 native fibre orbits | `restricted_power_val`, `restricted_orbit_iff_native` | κ,n and fibre elements |
| N6 decomposition | `interactionOrbitDecomposition`, both decomposition inverse laws, `interaction_decomposition_representative` | Final class, dependent-sum class or representative J |
| N7 least/common partition | `interaction_connected_least`, `interaction_finest_common_invariant`, `interaction_invariant_partition_iff` | Setoid ρ and the stated individual-generator conditions |
| N7 endpoint formulation | `interaction_least_generated_relation` | Setoid ρ containing base native relations and selected endpoint pairs |

The complete appendix exposes all parameters of every new theorem, including auxiliary and example statements. The source inventory additionally records definitions, structures, instances and generated constant types. Finite-classification helpers in the example module have explicit physical successor and finite-label premises, each discharged for the actual certified configuration; none is a hypothesis of N5–N7.

## 7. Physical controls and C1 provenance

| Control | Kernel-verified evidence |
|---|---|
| Empty F/selection | `empty_no_components`, `empty_selection_no_edges`; no interaction components for empty F and no selected edges for an empty selection |
| Isolated base class | `empty_selection_isolated` keeps the two blank singleton base orbits in different blocks; the general `empty_selection_block_iff_native` retains every base class for empty selection |
| One selected join/loop site | `single_join_loop_incidence`: distinct blank base classes are connected by the site edge, while shared-old endpoints name the same base class and give a loop; archived actual singleton join/split controls remain preserved |
| Adjacent empty interval | `adjacent_empty_interval_and_distinct_sites` retains the zero-step first return, distinct interval identities and two different selected physical sites; the actual Y factor moves the empty label to its other endpoint label within the block |
| Parallel sites and two final orbits | `c1_parallel_sites`, `c1_one_interaction_component`, `c1_two_old_and_final_orbits`, `c1_final_orbit_map_not_injective`, `c1_two_actual_final_curves` |
| Order independence / different events | `c1_orders_same_permutation_blocks`; `orders_same_final_different_first_event` uses separated physical sites whose opposite orders begin with actual split and join respectively, despite equal final permutations and block partitions |
| Shared cell identities | `shared_cell_identities_not_collapsed` proves unequal actual arcs, equal cell coordinates and different untouched interaction blocks |

The [physical-example results](phase3_D5b3_evidence/final/physical_example_results.json) contain seven groups with complete audited types. All are physical Truchet controls; no abstract four-label example substitutes for an extraction certificate.

C1's old configuration is the blank checkerboard toggled at `(-1,0)` and `(-1,1)`, with full F=`[(0,0),(0,1)]`. Its four interval labels have entry ends `(0,0,N)`, `(0,0,S)`, `(0,1,E)`, `(0,1,W)`. `c1_first_returns` checks every physical port and excludes every earlier F-hit. Termination is then derived, not assumed, and `c1_extracted_matching` identifies the existing geometrically extracted S.

| Initial port | Actual first-return endpoint | Raw arc count |
|---|---|---|
| `(0,0,N)` | `(0,1,S)` | 0 |
| `(0,0,E)` | `(0,1,E)` | 2 |
| `(0,0,S)` | `(0,1,N)` | 8 |
| `(0,0,W)` | `(0,1,W)` | 2 |
| `(0,1,N)` | `(0,0,S)` | 8 |
| `(0,1,E)` | `(0,0,E)` | 2 |
| `(0,1,S)` | `(0,0,N)` | 0 |
| `(0,1,W)` | `(0,0,W)` | 2 |

Ordinary kernel-accepted `decide` checks the finite trajectory and tile tables. Extracted interval identities are proved through archived matching/entry bijections, never by assigning an abstract expected S. The actual old successor is `(0 2)(1 3)`, physical factors are `(0 1)` and `(2 3)`, and the actual final successor is `(0 3)(1 2)`. Native classification and numeric counts use explicit quotient bijections with verified label coverage. `c1_final_agrees` proves outside-F agreement, so the archived reconstruction bijection additionally certifies exactly two actual final affected curves.

Thus the relevant C1 first-return, interval-permutation and interaction-block claims no longer remain merely computed. Its manuscript marks γ/K, directed curve periods, boxes, embedding/non-crossing interpretation and any LLRR-lap realisation are not new formal claims here. Historical D5a documentation retains its original status labels unchanged; this report records the newly proved portion. D5a C2/C3 geometry controls remain outside D5b.3.

For the order/event negative control, the fixed old extraction frame is blank with F=`[(0,0),(4,0)]`, and the base U is blank toggled at `(0,0)`. Lists `[(0,0),(4,0)]` and their reversal have the same final bijection and block partition. At that same initial U, the first site's actual surgery is a split at `(0,0)` versus a join at `(4,0)`. The proof uses the frozen current native/physical surgery theorem with derived outside-F agreement. It does not infer chronological event equality from commuting products.

## 8. Verification, diagnostics and preservation

Run the current non-overwriting Phase III entry point:

```sh
sh scripts/verify_phase3.sh
# Optional isolated rerun:
sh scripts/verify_phase3.sh --out .lake/phase3_D5b3/review_audit
```

Fresh outputs are in [phase3_D5b3_evidence/final](phase3_D5b3_evidence/final/verification_summary.json); temporary probes are in ignored `.lake/phase3_D5b3/`. The four internal checkpoint audits are retained under `checkpoints/`. Each compiled the aggregate and root build, recorded named/generated types, scanned sources and probes, audited every transitive project dependency and compared all 2,282 prior records and prior Phase III types individually. The final checkpoint was reaudited after a proof-expression refinement; `checkpoint4_final` describes the completed source.

The first full audit detected an additional lazy equation lemma `TurmiteLean.SequentialRepairing.toggle.eq_1` generated when the new C1 agreement proof asked the simplifier to unfold the archived function. It changed no existing file or declaration and depended only on permitted foundations. Its diagnostics are preserved under `diagnostics/initial_namespace_audit`. The new proof was rewritten to expose the singleton switch expression directly, avoiding creation of an auxiliary in the archived namespace. No archived source or inventory was changed, and no exception to baseline preservation was adopted. The corrected checkpoint and full audit enforce that all new project constants lie in Phase III and that the complete non-Phase-III environment remains the original 2,114-record inventory.

The final audit captures exact named declarations, types and every generated constant; rejects project declarations without proofs; scans nested Phase III sources and all new probes; and allows only `propext`, `Classical.choice`, `Quot.sound`. It compares D5b.1's 72 named declarations/78 type and dependency records and D5b.2's 72 named declarations/90 records individually, including their generated auxiliaries. It also preserves the 466 Phase II named declarations, 562 additional constant types, 2,114 Phase II records and original 738 signatures/1,552 records. The separate archived read-only audit executes all 59 commands in fresh output and reproduces the original signature/dependency outputs byte-identically. No external Lake package is present.

Every audit command rechecks all unchanged existing hashes, the exact two authorised update transformations, branch, HEAD, index and release tag objects/targets. All 871 committed files also receive Git-blob comparisons before and after verification. Six consulted reference hashes remain unchanged; both protected trees were accessed read-only. Git whitespace is checked without staging.

The machine-readable [verification summary](phase3_D5b3_evidence/final/verification_summary.json), [preservation results](phase3_D5b3_evidence/final/preservation_results.json), exact [new theorem statements](phase3_D5b3_evidence/final/D5b3_theorem_statements.txt), [all new constant types](phase3_D5b3_evidence/final/D5b3_all_constant_statements.txt) and [new kernel audit](phase3_D5b3_evidence/final/D5b3_kernel_audit.txt) are authoritative. Exact inventories are reproducible; build-cache output and timing logs describe the particular run. Counts refer to declarations/records rather than independent mathematical results.

Final result: **PASS**. All 18 final audit commands and all 59 separately executed archived commands exited 0. The Phase III aggregate builds successfully (47 jobs), the root target builds successfully (35 jobs), and individual new module compiles produce no warnings or errors.

| Audited item | Final result |
|---|---|
| New D5b.3 source declarations | 153: 89 theorems, 55 definitions, 5 abbreviations, 2 standard decidability instances, 1 selection structure and 1 walk inductive |
| New kernel/type records | 233, covering all named declarations and 80 generated constants |
| All Phase III names/theorems | 297 names, including 195 theorems |
| All Phase III kernel/type records | 401 = 78 D5b.1 + 90 D5b.2 + 233 D5b.3 |
| Combined project records | 2,515 = 2,114 preserved Phase II + 401 Phase III |
| Earlier Phase III inventories | All 144 names and 168 records/types preserved individually, including all 24 generated types |
| Phase II / A–C2 | All 466 Phase II names, 562 additional types, 2,114 records and the original 738 signatures/1,552 records preserved |
| Existing files | All 871 committed blobs unchanged; 1,074 preflight files byte-identical, with only the two authorised aggregate/wrapper transformations |
| Physical controls | Seven groups, all `KERNEL_PASS`; no abstract substitute; physical C1 certified |
| Foundations / dependencies / scans | Only the three approved foundations; no external package; nested proof and probe scans pass |
| Git whitespace / tags / index | PASS; tags and index unchanged |

Generated constants include selection fields/recursors, finite-walk constructors/recursors, quotient/subtype proofs and finite decision auxiliaries. Every generated type and transitive dependency is audited, including declarations that use no axioms. The complete source-name/kind/line inventory is [D5b3_declarations.json](phase3_D5b3_evidence/final/D5b3_declarations.json).

Both immutable annotated tags remain:

| Tag | Annotated object | Commit target |
|---|---|---|
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |

The index SHA-256 remains `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4`. Source, verifier and output hashes are recorded in the final summary and output manifest. No new exception to any historical source-hash baseline is introduced.

## 9. Review boundary and remaining obligations

No mathematical error, stronger termination assumption or altered D5a N5–N7 statement was required. Dependent quotient transport and physical finite certificates were made explicit. The new source retains exact cell identities, empty labels, isolated vertices, loops and parallel site edges. The C1 counterexample verifies why final native classes generally only surject onto interaction components.

D5b.4 remains unimplemented. It needs separately authorised explicit old γ/STAR data, derivation of companion rotation and same-piece incidence after self-surgery, and a typed reduction from the relevant site graph to H_piece. N6 does not supply a one-final-curve-per-companion-block bijection. D5b.5 remains unimplemented: final flanking-box containment can reuse D3 after membership proofs, while whole old-component retention still needs its own old-owner support decomposition/transfer. No boxes, bin promotion, Jordan topology, dynamics or scaling work began here.

No staging, commit, tag, merge, rebase or push occurred. HEAD remains the v2 archive commit on `phase3-D5-attachments-spec`; both release tags and index are unchanged. Tracked/staged diffs are empty, while authorised Phase III files intentionally remain untracked. D5b.3 stops here for independent mathematical review before further authorisation.

## 10. Complete new theorem inventory

The appendix copies the kernel-printed `#check @` type of every new theorem, exposing all section arguments and quantified hypotheses. A printed `⋯` abbreviates an existing proof term; it does not mark a missing proof or premise. Names, kinds, source locations and exact definition/generated types are retained in the audit inventories as well.

### `site_intervals_distinct`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:19](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_intervals_distinct : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  TurmiteLean.Phase3.siteInterval T F h x false ≠ TurmiteLean.Phase3.siteInterval T F h x true
```

### `site_darts_distinct`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:35](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_darts_distinct : ∀ (F : TurmiteLean.ExchangedCells) (A : TurmiteLean.Phase3.SiteSelection F)
  (x : TurmiteLean.Phase3.SelectedSite A), (x, false) ≠ (x, true)
```

### `site_adjacent_symm`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:46](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_adjacent_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) {O P : TurmiteLean.Phase3.InteractionVertex T F h U},
  TurmiteLean.Phase3.SiteAdjacent T F h U A O P → TurmiteLean.Phase3.SiteAdjacent T F h U A P O
```

### `site_connected_refl`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:55](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_connected_refl : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (O : TurmiteLean.Phase3.InteractionVertex T F h U),
  TurmiteLean.Phase3.SiteConnected T F h U A O O
```

### `site_connected_trans`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:57](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_connected_trans : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) {O P Q : TurmiteLean.Phase3.InteractionVertex T F h U},
  TurmiteLean.Phase3.SiteConnected T F h U A O P →
    TurmiteLean.Phase3.SiteConnected T F h U A P Q → TurmiteLean.Phase3.SiteConnected T F h U A O Q
```

### `site_connected_symm`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:64](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_connected_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) {O P : TurmiteLean.Phase3.InteractionVertex T F h U},
  TurmiteLean.Phase3.SiteConnected T F h U A O P → TurmiteLean.Phase3.SiteConnected T F h U A P O
```

### `interaction_component_eq_iff`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:83](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_component_eq_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (O P : TurmiteLean.Phase3.InteractionVertex T F h U),
  TurmiteLean.Phase3.interactionComponent T F h U A O = TurmiteLean.Phase3.interactionComponent T F h U A P ↔
    TurmiteLean.Phase3.SiteConnected T F h U A O P
```

### `block_eq_iff`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:87](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.block_eq_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J K : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A J = TurmiteLean.Phase3.blockOf T F h U A K ↔
    TurmiteLean.Phase3.SiteConnected T F h U A (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J)
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U K)
```

### `interaction_block_representative`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:91](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_block_representative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A),
  ∃ J, TurmiteLean.Phase3.blockOf T F h U A J = κ
```

### `site_factor_first`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:98](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_factor_first : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  TurmiteLean.Phase2.intervalEndSwitch T F h x (TurmiteLean.Phase3.siteInterval T F h x false) =
    TurmiteLean.Phase3.siteInterval T F h x true
```

### `site_factor_second`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:109](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_factor_second : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  TurmiteLean.Phase2.intervalEndSwitch T F h x (TurmiteLean.Phase3.siteInterval T F h x true) =
    TurmiteLean.Phase3.siteInterval T F h x false
```

### `site_factor_support`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:113](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_factor_support : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalEndSwitch T F h x J ≠ J ↔
    J = TurmiteLean.Phase3.siteInterval T F h x false ∨ J = TurmiteLean.Phase3.siteInterval T F h x true
```

### `interaction_base_invariant`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:126](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_base_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A (TurmiteLean.Phase2.currentSuccessor T F h U J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

### `interaction_base_inverse_invariant`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:132](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_base_inverse_invariant : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A (TurmiteLean.Phase2.currentPredecessor T F h U J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

### `interaction_factor_invariant`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:138](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_factor_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (x : TurmiteLean.Phase3.SelectedSite A)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A (TurmiteLean.Phase2.intervalEndSwitch T F h x.val J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

### `interaction_factor_inverse_invariant`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:149](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_factor_inverse_invariant : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (x : TurmiteLean.Phase3.SelectedSite A)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A ((TurmiteLean.Phase2.intervalEndSwitchBijection T F h x.val).invFun J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

### `end_switch_at_selected_cell`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:162](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.end_switch_at_selected_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.endSwitchAt T F h x.val J = TurmiteLean.Phase2.intervalEndSwitch T F h x J
```

### `selected_successor_factorisation`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:167](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.selected_successor_factorisation : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (xs : List F.CellIn)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.toggleSites U xs) J =
    TurmiteLean.Phase2.currentSuccessor T F h U (TurmiteLean.Phase2.endSwitchProduct T F h (List.map Subtype.val xs) J)
```

### `interaction_product_invariant`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:178](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_product_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (xs : List F.CellIn),
  (∀ (x : F.CellIn), x ∈ xs → x ∈ A.sites) →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.blockOf T F h U A (TurmiteLean.Phase2.endSwitchProduct T F h (List.map Subtype.val xs) J) =
        TurmiteLean.Phase3.blockOf T F h U A J
```

### `interaction_final_invariant`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:189](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_final_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A
      (TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selectedConfiguration U A) J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

### `interaction_inverse_invariant`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:194](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_inverse_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A
      (TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.Phase3.selectedConfiguration U A) J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

### `interaction_power_invariant`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:200](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_power_invariant : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (n : Nat) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.blockOf T F h U A
      (TurmiteLean.Phase2.currentIntervalPower T F h (TurmiteLean.Phase3.selectedConfiguration U A) n J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

### `interaction_native_containment`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:206](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_native_containment : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) {J K : TurmiteLean.Phase2.Interval T F h},
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selectedConfiguration U A) J K →
    TurmiteLean.Phase3.blockOf T F h U A J = TurmiteLean.Phase3.blockOf T F h U A K
```

### `site_adjacent_perm`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:213](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_adjacent_perm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    ∀ (O P : TurmiteLean.Phase3.InteractionVertex T F h U),
      TurmiteLean.Phase3.SiteAdjacent T F h U A O P ↔ TurmiteLean.Phase3.SiteAdjacent T F h U B O P
```

### `site_connected_of_perm`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:221](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_connected_of_perm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    ∀ {O P : TurmiteLean.Phase3.InteractionVertex T F h U},
      TurmiteLean.Phase3.SiteConnected T F h U A O P → TurmiteLean.Phase3.SiteConnected T F h U B O P
```

### `interaction_blocks_order_independent`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:227](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_blocks_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    ∀ (J K : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.blockOf T F h U A J = TurmiteLean.Phase3.blockOf T F h U A K ↔
        TurmiteLean.Phase3.blockOf T F h U B J = TurmiteLean.Phase3.blockOf T F h U B K
```

### `selected_permutation_order_independent`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:233](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.selected_permutation_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selectedConfiguration U A) J =
        TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selectedConfiguration U B) J
```

### `selected_inverse_order_independent`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:239](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.selected_inverse_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    ∀ (J : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.Phase3.selectedConfiguration U A) J =
        TurmiteLean.Phase2.currentPredecessor T F h (TurmiteLean.Phase3.selectedConfiguration U B) J
```

### `selected_bijection_order_independent`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:246](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.selected_bijection_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.SiteSelection F),
  A.sites.Perm B.sites →
    TurmiteLean.Phase2.currentSegmentPermutation T F h (TurmiteLean.Phase3.selectedConfiguration U A) =
      TurmiteLean.Phase2.currentSegmentPermutation T F h (TurmiteLean.Phase3.selectedConfiguration U B)
```

### `native_to_interaction_class`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:255](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.native_to_interaction_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.nativeToInteraction T F h U A
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selectedConfiguration U A) J) =
    TurmiteLean.Phase3.blockOf T F h U A J
```

### `native_to_interaction_surjective`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:259](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.native_to_interaction_surjective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A),
  ∃ O, TurmiteLean.Phase3.nativeToInteraction T F h U A O = κ
```

### `interaction_restriction_left_inv`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:276](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_restriction_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A)
  (J : TurmiteLean.Phase3.InteractionFibre T F h U A κ),
  (TurmiteLean.Phase3.interactionRestriction T F h U A κ).invFun
      ((TurmiteLean.Phase3.interactionRestriction T F h U A κ).toFun J) =
    J
```

### `interaction_restriction_right_inv`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:281](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_restriction_right_inv : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A)
  (J : TurmiteLean.Phase3.InteractionFibre T F h U A κ),
  (TurmiteLean.Phase3.interactionRestriction T F h U A κ).toFun
      ((TurmiteLean.Phase3.interactionRestriction T F h U A κ).invFun J) =
    J
```

### `restricted_power_val`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:292](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.restricted_power_val : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A) (n : Nat)
  (J : TurmiteLean.Phase3.InteractionFibre T F h U A κ),
  (TurmiteLean.Phase3.restrictedPower T F h U A κ n J).val =
    TurmiteLean.Phase2.currentIntervalPower T F h (TurmiteLean.Phase3.selectedConfiguration U A) n J.val
```

### `restricted_orbit_iff_native`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:305](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.restricted_orbit_iff_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A)
  (J K : TurmiteLean.Phase3.InteractionFibre T F h U A κ),
  TurmiteLean.Phase3.RestrictedOrbit T F h U A κ J K ↔
    TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selectedConfiguration U A) J.val K.val
```

### `interaction_orbit_rep_at`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:338](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_orbit_rep_at : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (κ : TurmiteLean.Phase3.InteractionComponent T F h U A)
  (J : TurmiteLean.Phase2.Interval T F h) (member : TurmiteLean.Phase3.blockOf T F h U A J = κ),
  ⟨κ, TurmiteLean.Phase3.restrictedOrbitClass T F h U A κ ⟨J, member⟩⟩ =
    TurmiteLean.Phase3.interactionOrbitRepresentative T F h U A J
```

### `interaction_orbit_rep_well_defined`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:345](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_orbit_rep_well_defined : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) {J K : TurmiteLean.Phase2.Interval T F h},
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h (TurmiteLean.Phase3.selectedConfiguration U A) J K →
    TurmiteLean.Phase3.interactionOrbitRepresentative T F h U A J =
      TurmiteLean.Phase3.interactionOrbitRepresentative T F h U A K
```

### `interaction_decomposition_left_inv`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:368](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_decomposition_left_inv : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F)
  (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (TurmiteLean.Phase3.selectedConfiguration U A)),
  TurmiteLean.Phase3.interactionOrbitReassemble T F h U A (TurmiteLean.Phase3.interactionOrbitDecompose T F h U A O) = O
```

### `interaction_decomposition_right_inv`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:373](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_decomposition_right_inv : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (S : TurmiteLean.Phase3.InteractionOrbitSum T F h U A),
  TurmiteLean.Phase3.interactionOrbitDecompose T F h U A (TurmiteLean.Phase3.interactionOrbitReassemble T F h U A S) = S
```

### `interaction_decomposition_representative`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:388](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.interaction_decomposition_representative : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (J : TurmiteLean.Phase2.Interval T F h),
  (TurmiteLean.Phase3.interactionOrbitDecomposition T F h U A).toFun
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h (TurmiteLean.Phase3.selectedConfiguration U A) J) =
    TurmiteLean.Phase3.interactionOrbitRepresentative T F h U A J
```

### `invariant_relation_base_power`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:392](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.invariant_relation_base_power : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (ρ : Setoid (TurmiteLean.Phase2.Interval T F h)),
  (∀ (J : TurmiteLean.Phase2.Interval T F h), Setoid.r J (TurmiteLean.Phase2.currentSuccessor T F h U J)) →
    ∀ (n : Nat) (J : TurmiteLean.Phase2.Interval T F h),
      Setoid.r J (TurmiteLean.Phase2.currentIntervalPower T F h U n J)
```

### `invariant_relation_base_native`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:399](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.invariant_relation_base_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (ρ : Setoid (TurmiteLean.Phase2.Interval T F h)),
  (∀ (J : TurmiteLean.Phase2.Interval T F h), Setoid.r J (TurmiteLean.Phase2.currentSuccessor T F h U J)) →
    ∀ {J K : TurmiteLean.Phase2.Interval T F h}, TurmiteLean.Phase2.CurrentIntervalOrbit T F h U J K → Setoid.r J K
```

### `interaction_connected_least`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:409](../TurmiteLean/Phase3/InteractionBlocks.lean).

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

### `interaction_finest_common_invariant`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:441](../TurmiteLean/Phase3/InteractionBlocks.lean).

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

### `interaction_invariant_partition_iff`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:447](../TurmiteLean/Phase3/InteractionBlocks.lean).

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

### `invariant_relation_from_endpoint_pairs`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:458](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.invariant_relation_from_endpoint_pairs : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (A : TurmiteLean.Phase3.SiteSelection F) (ρ : Setoid (TurmiteLean.Phase2.Interval T F h)),
  (∀ (x : TurmiteLean.Phase3.SelectedSite A),
      Setoid.r (TurmiteLean.Phase3.siteInterval T F h x.val false) (TurmiteLean.Phase3.siteInterval T F h x.val true)) →
    ∀ (x : TurmiteLean.Phase3.SelectedSite A) (J : TurmiteLean.Phase2.Interval T F h),
      Setoid.r J (TurmiteLean.Phase2.intervalEndSwitch T F h x.val J)
```

### `interaction_least_generated_relation`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:470](../TurmiteLean/Phase3/InteractionBlocks.lean).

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

### `site_connected_empty_iff`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:478](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.site_connected_empty_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F),
  A.sites = [] →
    ∀ (O P : TurmiteLean.Phase3.InteractionVertex T F h U), TurmiteLean.Phase3.SiteConnected T F h U A O P ↔ O = P
```

### `empty_selection_block_iff_native`

Source: [TurmiteLean/Phase3/InteractionBlocks.lean:492](../TurmiteLean/Phase3/InteractionBlocks.lean).

```lean
TurmiteLean.Phase3.empty_selection_block_iff_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F),
  A.sites = [] →
    ∀ (J K : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase3.blockOf T F h U A J = TurmiteLean.Phase3.blockOf T F h U A K ↔
        TurmiteLean.Phase2.CurrentIntervalOrbit T F h U J K
```

### `InteractionBlocksExamples.c1_first_returns`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:33](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_first_returns : ∀ (i : Fin 2) (s : Fin 4),
  TurmiteLean.SegmentExtraction.FirstReturn TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
    TurmiteLean.Phase3.InteractionBlocksExamples.c1F
    (TurmiteLean.ReconstructionExamples.indexedPort TurmiteLean.Phase3.InteractionBlocksExamples.c1F i s)
    (TurmiteLean.Phase3.InteractionBlocksExamples.c1Endpoint i s)
    (TurmiteLean.Phase3.InteractionBlocksExamples.c1Length i s)
```

### `InteractionBlocksExamples.c1_terminates`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:40](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates : TurmiteLean.SegmentExtraction.Terminates
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1F
```

### `InteractionBlocksExamples.c1_extracted_matching`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:48](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_extracted_matching : ∀
  (p : TurmiteLean.Phase3.InteractionBlocksExamples.c1F.Port),
  (TurmiteLean.SegmentExtraction.matching TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
          TurmiteLean.Phase3.InteractionBlocksExamples.c1F
          TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates).mate
      p =
    TurmiteLean.Phase3.InteractionBlocksExamples.c1ComputedMate p
```

### `InteractionBlocksExamples.c1_entry_label`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:64](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_entry_label : ∀ (i : Fin 4),
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Label (TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry i).val = i
```

### `InteractionBlocksExamples.c1_entry_cover`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:68](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_entry_cover : ∀
  (p : TurmiteLean.Phase2.EntryPort TurmiteLean.Phase3.InteractionBlocksExamples.c1F),
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Entry (TurmiteLean.Phase3.InteractionBlocksExamples.c1Label p.val) = p
```

### `InteractionBlocksExamples.c1_interval_cover`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:77](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_intervals_distinct`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:82](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
@TurmiteLean.Phase3.InteractionBlocksExamples.c1_intervals_distinct : ∀ {i j : Fin 4},
  i ≠ j →
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i ≠
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval j
```

### `InteractionBlocksExamples.c1_successor_from_physical_pairing`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:92](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_old_successor`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:105](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_old_successor : ∀ (i : Fin 4),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval (TurmiteLean.Phase3.InteractionBlocksExamples.c1OldNext i)
```

### `InteractionBlocksExamples.c1_final_successor`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:108](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_final_successor : ∀ (i : Fin 4),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
        TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection)
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval (TurmiteLean.Phase3.InteractionBlocksExamples.c1FinalNext i)
```

### `InteractionBlocksExamples.c1_interval_label`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:115](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_interval_label : ∀ (i : Fin 4),
  TurmiteLean.Phase3.InteractionBlocksExamples.c1IntervalLabel
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i) =
    i
```

### `InteractionBlocksExamples.c1_native_classification`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:119](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_old_orbits`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:145](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_old_orbits : ∀ (i j : Fin 4),
  TurmiteLean.Phase2.CurrentIntervalOrbit TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Old (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval i)
      (TurmiteLean.Phase3.InteractionBlocksExamples.c1Interval j) ↔
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Parity i = TurmiteLean.Phase3.InteractionBlocksExamples.c1Parity j
```

### `InteractionBlocksExamples.c1_final_orbits`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:149](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_native_count`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:154](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_two_old_and_final_orbits`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:169](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_site_labels`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:174](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_parallel_sites`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:189](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_one_block`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:219](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_one_interaction_component`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:240](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_one_interaction_component : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.InteractionComponent TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
    TurmiteLean.Phase3.InteractionBlocksExamples.c1F TurmiteLean.Phase3.InteractionBlocksExamples.c1_terminates
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Old TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection)
  1
```

### `InteractionBlocksExamples.c1_final_orbit_map_not_injective`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:249](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_final_agrees`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:259](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_final_agrees : TurmiteLean.SequentialRepairing.AgreeOutside
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
  (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
    TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection)
  TurmiteLean.Phase3.InteractionBlocksExamples.c1F
```

### `InteractionBlocksExamples.c1_two_actual_final_curves`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:273](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_two_actual_final_curves : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.InteractionBlocksExamples.c1F.AffectedComponents
    (TurmiteLean.Phase3.selectedConfiguration TurmiteLean.Phase3.InteractionBlocksExamples.c1Old
      TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection))
  2
```

### `InteractionBlocksExamples.c1_factor_from_entries`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:281](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_factor_tables`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:292](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.c1_selected_orders_perm`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:297](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.c1_selected_orders_perm : TurmiteLean.Phase3.InteractionBlocksExamples.c1Selection.sites.Perm
  TurmiteLean.Phase3.InteractionBlocksExamples.c1Reverse.sites
```

### `InteractionBlocksExamples.c1_orders_same_permutation_blocks`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:299](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.empty_no_components`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:308](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.empty_no_components : ∀ (T U : TurmiteLean.Configuration)
  (κ :
    TurmiteLean.Phase3.InteractionComponent T TurmiteLean.GeometricExamples.empty ⋯ U
      (TurmiteLean.Phase3.InteractionBlocksExamples.noSites TurmiteLean.GeometricExamples.empty)),
  False
```

### `InteractionBlocksExamples.empty_selection_no_edges`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:315](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.empty_selection_no_edges : ∀ (F : TurmiteLean.ExchangedCells)
  (x : TurmiteLean.Phase3.SelectedSite (TurmiteLean.Phase3.InteractionBlocksExamples.noSites F)), False
```

### `InteractionBlocksExamples.single_blank_fixed_power`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:319](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.single_blank_fixed_power : ∀ (n : Nat) (i : Fin 2),
  TurmiteLean.Phase2.currentIntervalPower TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      TurmiteLean.GeometricExamples.blank n
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
    TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i
```

### `InteractionBlocksExamples.single_blank_distinct_base_orbits`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:326](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.single_blank_distinct_base_orbits : ¬TurmiteLean.Phase2.CurrentIntervalOrbit
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯ TurmiteLean.GeometricExamples.blank
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 0)
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ 1)
```

### `InteractionBlocksExamples.empty_selection_isolated`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:333](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.single_join_loop_incidence`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:343](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.adjacent_empty_interval_and_distinct_sites`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:365](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.shared_cell_identities_not_collapsed`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:381](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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

### `InteractionBlocksExamples.sep_mixed_agrees`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:394](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.sep_mixed_agrees : TurmiteLean.SequentialRepairing.AgreeOutside
  TurmiteLean.GeometricExamples.blank TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed
  TurmiteLean.GeometricExamples.separated
```

### `InteractionBlocksExamples.sep_mixed_first_successor`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:403](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.sep_mixed_first_successor : TurmiteLean.Phase2.currentSuccessor
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
    TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed
    (TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      TurmiteLean.Phase3.InteractionBlocksExamples.sepX false) =
  TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
    TurmiteLean.Phase3.InteractionBlocksExamples.sepX true
```

### `InteractionBlocksExamples.sep_mixed_far_fixed`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:418](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.sep_mixed_far_fixed : ∀ (b : Bool),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed
      (TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
        TurmiteLean.Phase3.InteractionBlocksExamples.sepY b) =
    TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      TurmiteLean.Phase3.InteractionBlocksExamples.sepY b
```

### `InteractionBlocksExamples.sep_mixed_far_not_native`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:427](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

```lean
TurmiteLean.Phase3.InteractionBlocksExamples.sep_mixed_far_not_native : ¬TurmiteLean.Phase2.CurrentIntervalOrbit
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
    TurmiteLean.Phase3.InteractionBlocksExamples.sepMixed
    (TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      TurmiteLean.Phase3.InteractionBlocksExamples.sepY false)
    (TurmiteLean.Phase3.siteInterval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
      TurmiteLean.Phase3.InteractionBlocksExamples.sepY true)
```

### `InteractionBlocksExamples.orders_same_final_different_first_event`

Source: [TurmiteLean/Phase3/InteractionBlocksExamples.lean:441](../TurmiteLean/Phase3/InteractionBlocksExamples.lean).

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
