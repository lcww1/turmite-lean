# Phase II D3 — Interval bounding-box reconstruction

2026-10-12. **D3 completed and kernel verified.** D4 and D5 have not begun.

For arbitrary old configuration T, finite duplicate-free exchanged-cell set F and
`h : SegmentExtraction.Terminates T F`, D3 constructs a native interval-orbit box from raw surviving-segment boxes and orbit-specific exchanged-cell contributions. The accepted principal theorem is

$$\boxed{\operatorname{orbitBox}(T,F,h,O)=
\operatorname{BoundingBoxReconstruction.curveBox}(T,F,h,\Psi(O)).}$$

It also equals the archived skeleton box at Φ(O), with the same integer extrema. The orbit box is defined independently as a finite hull; neither the physical curve box nor the skeleton box appears in its definition.

## Modules and assumptions

- [IntervalGeometry.lean](../TurmiteLean/Phase2/IntervalGeometry.lean): canonical interval/geometric-segment bijection, exact raw support and optional box, endpoint invariance and empty-segment results.
- [IntervalSupportReconstruction.lean](../TurmiteLean/Phase2/IntervalSupportReconstruction.lean): native membership, surviving-segment support, entry-end characterisation of exchanged support, exact physical support and finiteness.
- [IntervalBoundingBox.lean](../TurmiteLean/Phase2/IntervalBoundingBox.lean): independent finite hull, exactness, reconstruction, extrema, enumeration and representative invariance.
- [IntervalBoundingBoxExamples.lean](../TurmiteLean/Phase2/IntervalBoundingBoxExamples.lean): six geometric classifications, exhaustive native-orbit coverage, and four archived counterexample transfers.

All declarations use `TurmiteLean.Phase2`; examples use `TurmiteLean.Phase2.BoxExamples`. The [aggregate import](../TurmiteLean/Phase2/All.lean) now includes these four modules. The archived root import, configuration, sources and verifier remain unchanged.

The general mathematical inputs are exactly T, F and h. F's finite cell list and duplicate-freeness proof are part of `ExchangedCells`. No positive exchange count, universal curve closure, global finite configuration, continuous planar embedding, new topology, LLRR dynamics, diameter or scale-bin premise is introduced. Definitions retain the archived arc-supporting integer cell-coordinate convention.

Let `G = GeometricSkeleton.graph T F h`, `S = G.segment`, `R = G.repairing`, and `U = F.switchConfiguration T`. The preserved D2 maps are Φ = `intervalOrbitComponent` and Ψ = `(intervalOrbitReconstructionBijection T F h).toFun`. The preserved interval carrier is `Interval T F h = S.Edge`; its native orbit quotient and iteration-based relation are unchanged.

## Canonical interval geometry and raw boxes

`intervalGeometricSegmentBijection T F h` is exactly the archived `SegmentExtraction.segmentEdgeBijection T F h`, with the D1 interval carrier identified definitionally with its domain. Both inverse identities are explicitly available. Its forward map g satisfies

$$g(\operatorname{edge}_S(p))=\operatorname{SegmentExtraction.geometricSegment}(T,F,p).$$

This is a connection to the existing surviving connectivity class containing p, not a new extraction algorithm. `interval_geometry_at_endpoint` gives the same identity for any p whose S-edge is I.

The definitions are

```lean
def IntervalSupport (I : Interval T F h) (c : Cell) : Prop :=
  SegmentGeometry.Support T F (intervalGeometricSegment T F h I) c

noncomputable def intervalBox (I : Interval T F h) : OptionalBox :=
  SegmentGeometry.box T F h (intervalGeometricSegment T F h I)
```

`interval_support_iff`, `interval_support_finite` and `interval_box_exact` reuse the archived support, finite trace and exact box theorems. `interval_support_outside` proves that raw interval support contains no cell of F.

For a zero-length first return `FirstReturn T F p q 0` and `S.edge p = I`, `interval_empty_support` proves `¬ IntervalSupport T F h I c` for every c; `interval_empty_box` proves `intervalBox T F h I = BoundingBox.empty`. Neither definition assigns an endpoint or origin point to an empty raw segment.

Endpoint formulas `interval_support_at_endpoint` and `interval_box_at_endpoint` connect these objects directly to archived segment geometry. `interval_support_orientation` and `interval_box_orientation` reuse C1's first-return reversal invariance. The mate versions apply to every S-edge without an additional first-return parameter, using the archived matching-edge identity. No new segment orientation is chosen.

## Native membership and surviving-segment support

The membership definition is independently the native quotient equality

$$\operatorname{InOrbit}(O,I)\iff\operatorname{intervalOrbitClass}(I)=O.$$

`inOrbit_class_iff_connected` reuses D2's iteration/connectivity equivalence. `inOrbit_iff_component` then uses the verified component bijection and its inverse identities. The central theorem is

$$\boxed{\operatorname{InOrbit}(O,I)
\iff\operatorname{GeometricSupport.SegmentIn}(T,F,h,\Phi(O),g(I)).}$$

`inOrbit_iff_segmentIn` applies the archived `GeometricSupport.segmentIn_edge`. In the forward direction the unique entry end provides the port witness. In the reverse direction `interval_endpoint_component` proves that any endpoint of I lies in the same component as its canonical entry end, using D2's `normalize_component`. Injectivity of the quotient bijection recovers native orbit membership.

`OrbitSegmentSupport O c` is the existential union of raw `IntervalSupport I c` over `InOrbit O I`. `orbit_segment_support_iff` transfers this union to the exact surviving-segment term of C1's support decomposition. The reverse implication uses the inverse of the archived geometric-segment bijection and its right inverse, so every actual segment in the component has its native interval label represented.

## Orbit-specific exchanged-cell contributions

`OrbitExchangedSupport T F h O c` is the archived `GeometricSupport.ExchangedSupport` at Φ(O). This preserves the actual new R-arc identities and their component membership before projecting to cell coordinates.

The verified entry-end formula is

$$\boxed{\operatorname{OrbitExchangedSupport}(O,c)
\iff\exists I:\operatorname{InOrbit}(O,I)\land
\operatorname{intervalEnd}(I).val.cell.val=c.}$$

`orbit_exchanged_support_entry` starts from the archived `exchangedSupport_ports`. If the port witness is an entry, it already supplies the required interval. If it is an exit, `component_entry_at_same_cell` applies the actual repairing matching R: R reverses the flag, preserves the cell, and crosses an edge in the same skeleton component. D1's canonical entry/interval bijection gives the interval ending at that entry. The reverse implication takes the actual entry endpoint as a port witness.

This is a necessary clarification to the suggested proof route: **S-normalization preserves the component but need not preserve the cell coordinate.** For an empty adjacent segment it moves between different exchanged cells. Applying S-normalization alone to an exit witness would therefore not prove the cell equality. The physical local R-pair supplies an entry in the same cell. This follows from the existing repairing definition and D1 flip law; it is not a stronger hypothesis, a new orientation choice, or a mathematical obstruction to the requested theorem.

`orbit_exchanged_support_port` also proves that any labelled port contributes its own exchanged-cell coordinate to the orbit of its S-edge. `orbit_has_interval` proves every existing native orbit class has an interval representative by quotient induction. `orbit_exchanged_support_nonempty` follows by taking that interval's entry-end cell. These facts do not assume that the empty exchange set has a native orbit.

The construction never assigns all of `F.cells` to every orbit. In particular, the separated example excludes the other exchanged cell from the first orbit. In the shared-cell example the coordinate (0,0) contributes to two distinct native orbits through two distinct actual arcs; the curves are not identified by that shared coordinate.

## Exact physical support and finiteness

The definition is

$$\operatorname{OrbitSupport}(O,c)=
\operatorname{OrbitSegmentSupport}(O,c)\lor
\operatorname{OrbitExchangedSupport}(O,c).$$

`orbit_support_reconstruction` proves for every integer cell c

$$\boxed{\operatorname{OrbitSupport}(O,c)
\iff U.\operatorname{CurveSupport}(\Psi(O).val,c).}$$

It transfers the already verified `GeometricSupport.support_decomposition` through Φ and the definitional composition defining Ψ. It does not redo geometric path or arc reconstruction.

`orbit_support_finite` transfers `GeometricSupport.every_affected_support_finite` through this equivalence. No additional global finite-support assumption is introduced. `orbit_support_intervals` provides the equivalent union of each member interval's raw support and entry-end cell, which is the support underlying the finite box contributions.

## Independent orbit-box construction

`intervalLabels T F h` reuses the archived finite S-edge enumeration `BoundingBoxReconstruction.segmentEdges T F h`; `interval_labels_cover` proves it covers every interval. Lists may repeat labels and may be in any order.

For an arbitrary list `intervals`, the two contribution functions are

$$b_O(I)=\begin{cases}\operatorname{intervalBox}(I)&[I]=O,\\\mathrm{empty}&\text{otherwise},\end{cases}
\quad
x_O(I)=\begin{cases}\operatorname{point}(\operatorname{end}(I).cell)&[I]=O,\\\mathrm{empty}&\text{otherwise}.\end{cases}$$

The actual definitions are `orbitIntervalContribution`, `orbitEntryContribution`, `orbitSegmentBoxOn` and `orbitExchangedBoxOn`. `orbitBoxOn` takes the hull of their two list unions. `orbitBox O` applies this independent construction to `intervalLabels`:

$$\boxed{B(O)=\operatorname{Hull}
\left(\{B(I):[I]=O\},\{\operatorname{point}(\operatorname{end}(I).cell):[I]=O\}\right).}$$

Here Hull is the exact optional integer box containing the contributions, not a claim that the geometric support fills a rectangle. Empty raw interval boxes remain empty; their orbit can have nonempty exchanged-cell contributions.

`orbit_box_on_exact` uses C1's `exact_restrict`, `exact_point`, `BoundingBox.exact_family` and `exact_hull` to prove exactness for any exhaustive interval list. `orbit_box_exact` specialises it to the chosen finite enumeration. `orbit_box_supportBox` compares it with the independent finite-support box through `supportBox_exact` and `exact_unique`.

The principal `orbit_box_curveBox` follows solely from exact orbit support, exact physical curve support, and uniqueness of an exact box. Its definition does not use the curve box. `orbit_box_skeletonBox` composes the principal equality with C1's `bounding_box_reconstruction` at Φ(O). `orbit_box_extrema` applies the existing `BoundingBox.extrema` to the principal equality, preserving the optional four-tuple of integer extrema.

`orbit_box_nonempty` derives nonemptiness from the proved exchanged-support witness of an existing O and exactness. There is no assumed positive exchange count or assumed inhabited orbit carrier.

## Enumeration, representative and orientation independence

- `orbit_box_on_enumeration` proves equality for any two exhaustive lists by exactness and uniqueness.
- `orbit_box_on_membership` proves equality even for partial lists with the same members, using the archived `unionList_enumeration` twice. This establishes order and repetition invariance independently of completeness.
- `orbit_box_on_repeat` explicitly removes a repeated interval label.
- `orbit_box_representative` proves that native-orbit-equivalent interval representatives give the same orbit box, using the preserved native quotient relation.
- `orbit_box_orientation` proves the same box when either endpoint labels the underlying S-edge.
- Raw support and box endpoint invariance are proved separately in `IntervalGeometry`; the orbit construction continues to use the canonical geometric entry end for exchanged-cell points.

No representative choice enters the geometric forward map or native membership definition. Classical finite-list selection is justified by the already proved finite interval carrier, and the resulting hull is independent of that selection.

## Geometric classifications and counterexamples

All examples reuse archived configurations, termination witnesses, actual-arc box classifications and counterexamples. Their native orbit counts are the preserved D2 counts; D3 transfers the exact boxes to those orbits.

| Configuration | Native orbit count | Verified box result |
|---|---:|---|
| `empty`, arbitrary T | 0 | No native orbit or affected curve; no box inserted |
| `single`, `blank` | 1 | `joinedBox`: x,y extrema both −1 to 1 |
| `adjacent`, `blank` | 1 | `adjacentBox`: x −1 to 2; y −1 to 1 |
| `separated`, `blank` | 2 | `around 0` and `around 4`: x −1 to 1 and 3 to 5; y −1 to 1 |
| `clusters`, `blank` | 3 | `adjacentBox`, `around 4`, `around 8` (last x 7 to 9); pairwise distinct orbits |
| `single`, `sharedOld` | 2 | `northBox` [0,1]×[0,1] and `southBox` [−1,0]×[−1,0]; distinct native orbits |

`all_orbit_boxes` uses the proved interval representative of any existing O to transfer label-level classifications exhaustively. `separated_all_orbit_boxes`, `cluster_all_orbit_boxes` and `shared_all_orbit_boxes` make this coverage explicit. Single and adjacent boxes are already stated for every native orbit. The three explicit cluster representatives are distinct and use the archived left/middle/right coordinates, not newly invented geometry.

The four transferred counterexamples are:

1. `far_empty_interval_shortcut`: the actual empty segment between cells (10,0) and (11,0) has no raw support and an empty raw box, while its native orbit has `farBox` = [9,12]×[−1,1] and the relevant exchanged coordinate (10,0). Adding an origin point changes this exact box, as in C1.
2. `omitted_exchanged_cells_native_wrong`: in the archived `squareOld`/`square` example, every raw interval contribution of the selected unit-loop orbit is empty. For any interval list its restricted segment-box union is empty, while the independently reconstructed orbit box is `northBox`. `square_exchanged_support_reconstructs` proves this orbit's support is exactly its exchanged-cell support.
3. `all_exchanged_cells_native_wrong`: adding every cell of `separated.cells` to the first native orbit's box incorrectly extends it. `separated_other_cell_excluded` also proves that (4,0) is absent from that orbit's exchanged support, using its accepted exact box bounds.
4. `shared_cell_distinct_native_supports`: two distinct native orbits both have exchanged support at (0,0), through distinct actual new arcs. Their exact boxes are separately verified and distinct.

The square empty-raw-box transfer and separated coordinate exclusion are new consequences of the archived geometric results, not new geometric constructions. Every requested example is proved; no missing geometric obligation or weakened statement was required.

## Exact declaration names and hypotheses

The [D3 theorem inventory](phase2_D3_evidence/d3_theorem_statements.txt) contains the exact accepted signatures of all 73 named theorems. The [D3 declaration inventory](phase2_D3_evidence/d3_declaration_statements.txt) also includes all 21 definitions, and the [constant signatures](phase2_D3_evidence/d3_all_constant_statements.txt) include the ten generated constants. Lean elides some proof terms when printing specialised termination witnesses; their exact witnesses are named in the source.

In the tables, **H** means exactly `(T : Configuration)`, `(F : ExchangedCells)`, `(h : SegmentExtraction.Terminates T F)`. Let 𝓘 = `Interval T F h`, 𝒪 = `IntervalOrbitClass T F h`, and g = `intervalGeometricSegment T F h`. Every name in the next three tables has prefix `TurmiteLean.Phase2.`. Parameters listed after H are the complete additional inputs; endpoint/return/membership/equality premises are explicitly identified.

| Interval geometry declaration | Inputs after H | Verified content |
|---|---|---|
| `intervalGeometricSegmentBijection` (definition) | none | Existing S-edge/geometric-segment bijection |
| `intervalGeometricSegment` (definition) | `I : 𝓘` | Its geometric forward map |
| `interval_geometric_segment_edge` | `p : F.Port` | g(S.edge p) = archived geometric segment at p |
| `interval_geometric_segment_left_inv` | `I : 𝓘` | Inverse after g returns I |
| `interval_geometric_segment_right_inv` | `s : GeometricSegment T F` | g after inverse returns s |
| `IntervalSupport` (definition) | `I : 𝓘`, `c : Cell` | Archived raw support at g(I) |
| `intervalBox` (definition) | `I : 𝓘` | Archived optional box at g(I) |
| `interval_support_iff` | `I : 𝓘`, `c : Cell` | Exact connection with segment support |
| `interval_support_finite` | `I : 𝓘` | Finite raw support |
| `interval_box_exact` | `I : 𝓘` | Exact raw interval box |
| `interval_support_outside` | `I : 𝓘`, `c : Cell`, `hc : IntervalSupport I c` | `¬ F.Contains c` |
| `interval_geometry_at_endpoint` | `I : 𝓘`, `p : F.Port`, `endpoint : S.edge p = I` | g(I) = segment at p |
| `interval_support_at_endpoint` | same endpoint inputs, `c : Cell` | Raw support at either endpoint |
| `interval_box_at_endpoint` | same endpoint inputs | Raw box at either endpoint |
| `interval_support_orientation` | implicit `p q : F.Port`, `n : Nat`, `firstReturn : FirstReturn T F p q n`, `c : Cell` | Reversal support equivalence |
| `interval_box_orientation` | same return inputs, without c | Reversal box equality |
| `interval_support_mate` | `p : F.Port`, `c : Cell` | Support invariant under S-mate labelling |
| `interval_box_mate` | `p : F.Port` | Box invariant under S-mate labelling |
| `interval_empty_support` | implicit `I : 𝓘`, `p q : F.Port`; `FirstReturn T F p q 0`, `S.edge p = I`, `c : Cell` | No raw support at c |
| `interval_empty_box` | same zero-return and endpoint inputs, without c | Raw box is empty |

| Orbit support declaration | Inputs after H | Verified content |
|---|---|---|
| `InOrbit` (definition) | `O : 𝒪`, `I : 𝓘` | Native class equality |
| `inOrbit_class_iff_connected` | `I J : 𝓘` | Native membership iff entry-end connectivity |
| `interval_endpoint_component` | `I : 𝓘`, `p : F.Port`, `S.edge p = I` | Endpoint and entry end share component |
| `inOrbit_iff_component` | `O : 𝒪`, `I : 𝓘` | Native membership iff entry-end component is Φ(O) |
| `inOrbit_iff_segmentIn` | `O : 𝒪`, `I : 𝓘` | Central geometric segment membership equivalence |
| `OrbitSegmentSupport` (definition) | `O : 𝒪`, `c : Cell` | Union of member intervals' raw supports |
| `orbit_segment_support_iff` | `O : 𝒪`, `c : Cell` | Same surviving-segment term as C1 |
| `OrbitExchangedSupport` (definition) | `O : 𝒪`, `c : Cell` | Existing exchanged support at Φ(O) |
| `orbit_exchanged_support_iff` | `O : 𝒪`, `c : Cell` | Explicit archived support connection |
| `component_entry_at_same_cell` | `p : F.Port` | Entry witness in same component and cell |
| `orbit_exchanged_support_entry` | `O : 𝒪`, `c : Cell` | Exact entry-end cell characterisation |
| `OrbitSupport` (definition) | `O : 𝒪`, `c : Cell` | Raw-segment or exchanged support |
| `orbit_support_reconstruction` | `O : 𝒪`, `c : Cell` | Exact physical curve support at Ψ(O) |
| `orbit_support_finite` | `O : 𝒪` | Finite support from archived affected-curve theorem |
| `orbit_support_intervals` | `O : 𝒪`, `c : Cell` | Union of raw interval support and entry-end cells |
| `orbit_has_interval` | `O : 𝒪` | Proved representative existence |
| `orbit_exchanged_support_nonempty` | `O : 𝒪` | Proved exchanged-cell support witness |
| `orbit_exchanged_support_port` | `p : F.Port` | Port cell contributes to its S-edge's native orbit |

| Orbit box declaration | Inputs after H | Verified content |
|---|---|---|
| `intervalLabels` (definition) | none | Proven finite interval enumeration |
| `interval_labels_cover` | `I : 𝓘` | Exhaustive enumeration |
| `orbitIntervalContribution` (definition) | `O : 𝒪`, `I : 𝓘` | Native-membership-restricted raw box |
| `orbitEntryContribution` (definition) | `O : 𝒪`, `I : 𝓘` | Native-membership-restricted entry-cell point |
| `orbitSegmentBoxOn` (definition) | `O : 𝒪`, `intervals : List 𝓘` | Raw contribution hull |
| `orbitExchangedBoxOn` (definition) | same inputs | Entry-cell contribution hull |
| `orbitBoxOn` (definition) | same inputs | Hull of the two contributions |
| `orbit_box_on_exact` | same inputs, `covers : ∀ I, I ∈ intervals` | Exact reconstructed orbit support box |
| `orbitBox` (definition) | `O : 𝒪` | Independent hull over intervalLabels |
| `orbit_box_exact` | `O : 𝒪` | Exact orbit box |
| `orbit_box_supportBox` | `O : 𝒪` | Equality with finite orbit-support box |
| `orbit_box_curveBox` | `O : 𝒪` | Principal physical curve-box equality |
| `orbit_box_skeletonBox` | `O : 𝒪` | Equality with C1 skeletonBox at Φ(O) |
| `orbit_box_extrema` | `O : 𝒪` | Same optional integer extrema as physical curveBox |
| `orbit_box_on_enumeration` | `O : 𝒪`, `as bs : List 𝓘`, both exhaustive coverage proofs | Complete-list independence |
| `orbit_box_on_membership` | `O : 𝒪`, `as bs : List 𝓘`, `same : ∀ I, I ∈ as ↔ I ∈ bs` | Order/repetition invariance, even for partial lists |
| `orbit_box_on_repeat` | `O : 𝒪`, `I : 𝓘`, `intervals : List 𝓘` | Repeated label removed |
| `orbit_box_representative` | `I J : 𝓘`, `same : IntervalOrbit T F h I J` | Native representative independence |
| `orbit_box_orientation` | `p : F.Port` | S-mate endpoint labelling gives same orbit box |
| `orbit_box_nonempty` | `O : 𝒪` | Existing orbit's box is not empty |
| `orbit_box_edge_skeleton` | `p : F.Port` | Port-labelled orbit box equals its skeleton box |
| `orbit_box_edge_curve` | `p : F.Port` | Port-labelled orbit box equals archived newComponent box |

The following names have prefix `TurmiteLean.Phase2.BoxExamples.`. Fixed geometric carriers and witnesses are exactly those named in the source: `empty_terminates T`, `blank_terminates F`, `shared_terminates`, and `square_terminates`. The specialised rows have no omitted positivity, topology or dynamics assumptions.

| Example declaration | Complete variable inputs or premises | Verified content |
|---|---|---|
| `portOrbit` (definition) | H, `p : F.Port` | Native orbit of S.edge p |
| `all_orbit_boxes` | H, `expected : 𝓘 → OptionalBox`, `boxes : ∀ I, orbitBox [I] = expected I`, `O : 𝒪` | Exhaustive representative-based box transfer |
| `empty_orbits_and_curves` | `T : Configuration` | No orbit or affected curve |
| `empty_orbit_boxes` | T, O in the empty carrier | Vacuous empty-box equation |
| `single_orbit_boxes` | O in single/blank native quotient | Joined box |
| `adjacent_orbit_boxes` | O in adjacent/blank native quotient | Adjacent box |
| `separated_orbit_boxes` | I in separated/blank interval carrier | Box around entry-end x coordinate |
| `separated_port_boxes` | `p : separated.Port` | Box around p's x coordinate |
| `separated_all_orbit_boxes` | O in separated/blank quotient | Exhaustive separated classification |
| `secondSeparated` (definition) | none | Archived second cell's indexed north port |
| `separated_two_distinct_boxes` | none | Boxes around 0 and 4; native classes distinct |
| `cluster_orbit_boxes` | I in clusters/blank interval carrier | Archived clusterBox at entry end |
| `cluster_port_boxes` | `p : clusters.Port` | Archived clusterBox at p |
| `cluster_all_orbit_boxes` | O in clusters/blank quotient | Exhaustive cluster classification |
| `clusterLeft`, `clusterMiddle`, `clusterRight` (three definitions) | none | Indexed archived representatives at x 0, 4, 8 |
| `cluster_three_boxes` | none | Adjacent box and boxes around 4 and 8 |
| `cluster_three_distinct_orbits` | none | Three pairwise distinct native classes |
| `shared_orbit_boxes` | I in sharedOld/single interval carrier | Archived sharedBox at entry side |
| `shared_port_boxes` | `p : single.Port` | Archived sharedBox at p.side |
| `shared_all_orbit_boxes` | O in sharedOld/single quotient | Exhaustive shared classification |
| `shared_two_distinct_orbit_boxes` | none | North and south boxes; distinct native classes |
| `far_empty_interval_shortcut` | none | Empty raw interval, correct far orbit box/cell, origin shortcut rejected |
| `squareOrbit` (definition) | none | Native S-edge orbit at archived squareNorth |
| `square_interval_empty` | I in squareOld/square interval carrier, `member : InOrbit squareOrbit I` | Its raw interval box is empty |
| `square_orbit_segment_support_empty` | `c : Cell` | Selected orbit has no raw segment support |
| `square_segment_hull_empty` | any list of squareOld/square intervals | Restricted raw-box hull is empty |
| `square_exchanged_support_reconstructs` | `c : Cell` | Orbit support iff exchanged support |
| `square_native_box` | none | Exact northBox |
| `omitted_exchanged_cells_native_wrong` | any list of squareOld/square intervals | Raw-only hull empty, actual orbit box nonempty |
| `all_exchanged_cells_native_wrong` | none | All-F point addition gives an incorrect box |
| `separated_other_cell_excluded` | none | First orbit excludes exchanged cell (4,0) |
| `shared_cell_distinct_native_supports` | none | Distinct native classes and arcs both contribute (0,0) |

## Build and kernel-audit evidence

Initial integrity checks passed before new mathematical sources were created. [initial_integrity_check.json](phase2_D3_evidence/initial_integrity_check.json) records the D2 source and infrastructure hashes. The initial D2-only aggregate build, original build, archived verifier and Phase II audit are preserved under [initial](phase2_D3_evidence/initial/verification_summary.json). New output was redirected before the initial rerun so no historical D1/D2 evidence was overwritten.

The final [verification_summary.json](phase2_D3_evidence/verification_summary.json) records commands, output hashes, timestamps, durations and exit codes. Results with the pinned Lean 4.34.1 toolchain:

| Check or inventory | Result |
|---|---|
| `lake build TurmiteLean.Phase2.All` | PASS, 43 jobs |
| Independent compilation of all nine nested Phase II Lean modules | PASS |
| Archived `lake build` | PASS, 35 jobs |
| Independent archived `sh scripts/verify.sh` | PASS, original inventories unchanged |
| `sh scripts/verify_phase2.sh` | PASS |
| D3 explicitly named declarations | 94: 73 theorems, 21 definitions |
| Combined Phase II explicitly named declarations | 238: 173 theorems, 65 definitions/abbreviations |
| D3 additional audited kernel constants | 104: 94 named declarations and ten generated constants |
| Combined Phase II additions beyond A–C2 | 278 records |
| Combined A–C2 and Phase II audit | 1,830 records |
| Archived signatures / dependency records preserved | All 738 / 1,552 entries individually unchanged |
| Approved D2 combined Phase II signatures / additional records preserved | All 144 / 174 entries individually unchanged |
| Approved D1 signatures / additional records preserved | All 105 / 132 entries individually unchanged |
| Nested source, audit infrastructure and generated-probe scan | PASS, 13 Lean files |
| Custom axioms, proof placeholders or proof escapes | None |
| Permitted transitive foundations | Only `propext`, `Classical.choice`, `Quot.sound` |

The ten generated constants are named explicitly in the machine-readable summary. They include proof helpers, simplifier lemmas and equation declarations for the new D3 definitions; no additional imported A–C2 or D1/D2 equation was materialised by D3. All are included in the exact signature and transitive dependency audit. The two imported `Tile.switch` equations remain part of the preserved D1 inventory.

Evidence includes [combined declarations](phase2_D3_evidence/phase2_declarations.json), [combined statement inventory](phase2_D3_evidence/phase2_theorem_statements.txt), [combined kernel audit](phase2_D3_evidence/combined_kernel_axiom_audit.txt), [D3 additions](phase2_D3_evidence/d3_kernel_axiom_audit.txt), [source SHA-256 manifest](phase2_D3_evidence/verified_source_sha256.json), [preservation results](phase2_D3_evidence/baseline_preservation_results.json), [build log](phase2_D3_evidence/phase2_build.txt) and [archived verifier log](phase2_D3_evidence/archived_verify.txt). Canonical inventories are reproducible; build-cache logs and execution timings describe this run.

## Preservation and Git state

HEAD remains `c47a5eae91281790758b73ae1269d6a3f1386300` on `phase2-interval-permutation`. The archival annotated tag retains object `42d2726b4febe495af69462284d8ece9ef070c57` and resolves to the same commit.

All 106 archived files match their recorded hashes and committed blobs byte-for-byte. Both D0 documents, both D1 mathematical sources, both D2 mathematical sources, the D1/D2 reports, all 20 D1 evidence files and all 48 D2 evidence files remain byte-identical. Historical signatures, dependency records and verification logs were not rewritten. The archived verifier reproduces the original frozen C2 outputs exactly.

Initial and final D2 source hashes are identical:

| Source | SHA-256 |
|---|---|
| `OrbitReconstruction.lean` | `b2fb1e93ac6e9eeac3d93dcc02aa9f00c918b7a4d9acec082576583a8a0be822` |
| `OrbitReconstructionExamples.lean` | `8a4dc01524a78839e4eb486a83ecf89ad0d9127ecb744db0ca49d3342ccc034b` |

Only the authorised Phase II aggregate import and Python/shell verification entry point were extended. The Lean kernel-audit entry point is unchanged. The original infrastructure hashes are preserved in D2 evidence and in the new [preservation manifest](phase2_D3_evidence/preservation_manifest.json); current hashes are recorded separately in D3 evidence.

No operation wrote to either protected reference tree or used it as a command working directory. The index and tracked-file diff remain empty; approved D0–D3 work is intentionally unstaged/untracked. No commit, tag, merge, rebase or push was performed. The [final integrity check](phase2_D3_evidence/final_integrity_check.json) records the final preservation, log-hash, report and Git checks.

## Discrepancies and remaining D4 obligations

No requested mathematical statement failed and no hypothesis was strengthened. The same-cell entry witness requires the physical R-pair rather than applying S-normalization indiscriminately; this proof clarification is explained above and formally verified. Native membership remains independent of geometric membership, and the independently defined hull is compared with curveBox only after support reconstruction and exactness are proved.

D4 remains a separate, unauthorised future milestone. It must formulate and review the corrected local switching permutations on consistent interval/entry labels, prove their factorisation and justified commutation properties, and check the physical successor direction against D1's entry-Q and exit-Q-inverse conjugacies. D3 supplies geometric decorations for the resulting native orbits; it proves no local switching factorisation, hypergraph connectivity, bin promotion or LLRR-specific dynamics claim. D3 stops here for review.
