# Milestone C1 — exact cell-coordinate bounding-box reconstruction

2026-10-11. **C1-A through C1-G complete.** The Lean kernel accepts exact arc and cell-support decomposition, finite affected support, and the principal bounding-box reconstruction theorem. All six geometric examples and all four shortcut counterexamples compile. C2 has not been started.

## Convention established before implementation

The preliminary [geometry review](milestone_C1_geometry_review.md) was completed before writing C1 Lean code. MECHANISM §12gd D1, §12gj v2 S1′ and the referee implementations define boxes by extrema of integer coordinates of cells carrying internal arcs, including blank cells. Census widths add one to coordinate spans. This is Convention A, interpreted as frozen-curve arc support rather than historical walker visits.

The formal box does not enclose complete physical squares or analytically embedded quarter circles. Those have different geometric contributions; no equivalence with a continuous-curve bbox is claimed. Existing integer lattice geometry suffices. No real arithmetic, analytic embedding, Mathlib or dependency change was needed.

## Files and verification

| New module | Accepted content |
|---|---|
| `BoundingBox.lean` | Valid integer rectangles; explicit empty option; exact hull/order/containment laws; finite enumeration invariance; unique least support box |
| `SegmentGeometry.lean` | Actual residual segment support; exact first-return cell enumeration; finiteness; zero-length support and box; orientation and reversal invariance |
| `ExchangedArcGeometry.lean` | Internal arc quotient; independent actual curve support; R-edge embedding and injectivity; exact exchanged-arc image; unique reconstructed component |
| `GeometricSupport.lean` | S-edge/segment compatibility; both inclusions of arc decomposition; projected cell identity; finite affected support |
| `BoundingBoxReconstruction.lean` | Exact hull over S-edges and R-edges; principal box equality; all four optional extrema; equivalent endpoint hull; enumeration invariance |
| `BoundingBoxExamples.lean` | Independent exact actual-new-arc enumerations, six complete box classifications and their skeleton transfer |
| `BoundingBoxCounterexamples.lean` | Four kernel-checked failures of the proposed shortcuts |

Created geometry review, specification and this report. Extended library imports and the direct-compilation module list. The existing signature generator discovers all new named declarations; the namespace audit discovers all generated constants. Regenerated all verification evidence. README now describes C1; A/B1/B2 reports received only brief historical cross-references. Their mathematical Lean files, definitions, theorem statements and names were preserved.

Each substantial module was compiled directly and followed by a Lake build. The full `sh scripts/verify.sh` passes, including all prior modules, the Basic scaffold, source scan, complete theorem signatures and transitive kernel dependency audit. Lean 4.34.1 / Lake 5.0.0-src+5045d00 and the standard library remain the only dependencies. The final audit covers **1,198 project constants**, **548 named signatures**, **28 Lean source files** and a successful **27-job Lake build**. All writes and builds stayed in turmite-lean; both reference trees remained read-only. Reference scripts were inspected without executing them.

## Definitions, assumptions and proved conclusions

The inputs are exactly T : Configuration, F : ExchangedCells and h : SegmentExtraction.Terminates T F. F already supplies a finite distinct cell list. Termination supplies eventual return of every old trajectory from F, not finite new support or any reconstruction identity. A/B1/B2 derive matchings, residual traces and reconstruction from these inputs. C1 adds no mathematical assumption.

`BoundingBox` records ordered integer xmin/xmax/ymin/ymax. `OptionalBox = Option BoundingBox`, with `none` for empty support. `Below` is coordinate inclusion and is proved equivalent to containment of every point. `hull_below` proves leastness; associativity, commutativity, idempotence and both empty identities follow. `unionList_enumeration` accepts any two lists with equal membership, including repetitions. `Exact P b` means b contains P and is below every box containing P. Exact boxes are unique; choosing a finite enumeration therefore does not choose the resulting box.

`Configuration.Arc T` is an edge of T's actual internal perfect matching. It identifies only the two endpoints of that internal arc. It preserves the cell's other arc as a distinct object. `arcCell` and `arcCurve` are quotient maps with proved well-definedness. `CurveArcs T c a` is membership in the actual curve class; `CurveSupport` independently projects those arcs to their cell coordinates. Neither uses the skeleton or its contributions.

`SegmentGeometry.Support T F s c` requires an endpoint r of an internal arc at c, outside F, in s's existing residual component. Since that internal edge is retained, its partner is in the same residual component. External boundary endpoints at F are excluded. `support_trace` proves this definition equals the cells of indices j<n of a witnessed first return. The B1 trace theorem eliminates F endpoints and retains both sides of each unchanged internal arc. Finite traces give exact enumerations and support finiteness. `empty_support` and `empty_box` certify that n=0 contributes no geometry. `reverse_segment`, `orientation_support`, `orientation_box` and `reversed_trace_box` derive independence of endpoint choice from actual first-return connectivity and reversal.

`exchangedArc` sends an R-edge to its actual new internal arc. `exchangedArc_injective` and `exchangedArc_image` show that precisely the actual new arcs at F are represented, with their identities retained. `exchangedClass` is the skeleton component of its endpoints, well-defined because R connects them. `exchangedArc_reconstruction` identifies its actual curve class with B2's image of that component. `exchanged_arc_unique_component` proves existence and uniqueness for every actual new arc at F. It assigns arcs, then projects cells; a cell can occur in two distinct reconstructed supports.

## Exact support decomposition

Write T_new = F.switchConfiguration T, G = GeometricSkeleton.graph T F h and Gamma(C) = the value of B2's reconstruction map. The principal arc statement is:

```lean
TurmiteLean.GeometricSupport.arc_decomposition
  (T : Configuration) (F : ExchangedCells)
  (termination : SegmentExtraction.Terminates T F)
  (C : (GeometricSkeleton.graph T F termination).Component)
  (a : (F.switchConfiguration T).Arc) :
  (F.switchConfiguration T).CurveArcs
    ((Reconstruction.reconstructionBijection T F termination).toFun C).val a ↔
  (∃ s : SegmentExtraction.GeometricSegment T F,
    GeometricSupport.SegmentIn T F termination C s ∧
    GeometricSupport.SegmentArcs T F s a) ∨
  GeometricSupport.RepairArcs T F termination C a
```

The forward proof starts with an actual new-curve arc and a port representative of C. At an F-cell, B2 connectivity reflection puts that arc's port on C, giving its actual R-edge. Outside F, `new_path_decomposition` supplies a skeleton-connected port q and an actual residual tail to the arc. Its residual class is the existing geometric segment at q. The reverse proof transports that residual class into the new curve using `surviving_connected_new`; an R-edge uses `exchangedArc_reconstruction`. Thus both directions consume actual connectivity, with no decomposition hypothesis.

`support_decomposition` projects this proved arc identity to cells. `segmentIn_edge` explicitly relates segment membership to B1's `segmentEdgeBijection`. `exchangedSupport_ports` relates exchanged contributions to the component's actual R-endpoints. `support_ports` permits a finite endpoint enumeration. F has finitely many ports; every selected residual segment has a proved finite trace. Filtering and combining those traces with the appropriate port cells yields `affected_support_finite`. B2 surjectivity gives `every_affected_support_finite` for every independently defined affected new class. No claim of finite unaffected support is made.

## Principal box theorem and extrema

The exact principal statement is:

```lean
TurmiteLean.BoundingBoxReconstruction.bounding_box_reconstruction
  (T : Configuration) (F : ExchangedCells)
  (termination : SegmentExtraction.Terminates T F)
  (C : (GeometricSkeleton.graph T F termination).Component) :
  BoundingBoxReconstruction.curveBox T F termination
    ((Reconstruction.reconstructionBijection T F termination).toFun C) =
  BoundingBoxReconstruction.skeletonBox T F termination C
```

The left side is the exact finite box of independently defined actual curve support. The right side is the hull over a finite exhaustive list of S-edges of the boxes of their actual geometric segments, restricted to C, and a finite exhaustive list of R-edges of singleton coordinate boxes of their actual exchanged arcs, restricted to C. These lists come from already proved port/edge finiteness; the theorem requires no enumeration input.

`Exact` leastness, the proved support identity and B1's segment-edge bijection give `skeletonBox_exact`. Uniqueness then proves equality of the entire optional rectangle. `component_extrema_reconstruction` explicitly equates the optional tuple of all four extrema, preserving absence of extrema for empty support. The weaker containment claim is not substituted for equality.

`bounding_box_reconstruction_on` permits any exhaustive endpoint list. `edge_port_boxes` proves that this alternative finite hull equals the edge-based skeleton box. Repeated endpoints/edges cause no change. `enumeration_independent` proves equality for different endpoint enumerations. `switch_enumeration_independent`, `termination_enumeration` and `curveBox_exchange_enumeration` prove invariance when F itself is replaced by an extensionally equal cell enumeration, at any common global half-edge. No connectedness of F or exclusion of shared S/R edges appears in any general theorem.

## Independent finite examples

`actualArcs` enumerates powers of the actual new tiling from r and cross(r), retaining internal-arc identities. `actualArcs_exact` proves exact arc membership from positive periods and A's two-orbit theorem. `actualCells_exact` projects only after that proof. `actual_box` compares its finite box with the independently defined affected curve box. Standard trusted `decide` proves the concrete positive period identities and exact extrema; no native evaluation tactic is used. Period 24 is a common multiple, not a claimed minimal period, for the switched blank examples; period 4 suffices for the shared case.

| Existing geometric case | Affected curves (B2) | Exact coordinate boxes |
|---|---:|---|
| Empty F, any T | 0 | No affected curve; none is inserted |
| Single (0,0), old blank | 1 | [−1,1] × [−1,1] |
| Adjacent (0,0),(1,0), old blank | 1 | [−1,2] × [−1,1] |
| Separated (0,0),(4,0), old blank | 2 | [−1,1] × [−1,1]; [3,5] × [−1,1] |
| Clusters (0,0),(1,0),(4,0),(8,0), old blank | 3 | [−1,2] × [−1,1]; [3,5] × [−1,1]; [7,9] × [−1,1] |
| Shared S/R, old sharedOld, new blank | 2 | [0,1] × [0,1]; [−1,0] × [−1,0] |

The `*_boxes` theorems quantify over every port. B2's port coverage, exposed by `all_affected_boxes`, makes these classifications exhaustive for actual affected curves. The corresponding `*_skeleton_boxes` use the actual B2 reconstruction map and the principal box theorem. The empty case eliminates any alleged affected/skeleton class. B2's adjacent empty connection remains present; C1 proves that its segment box is empty.

## Kernel-checked counterexamples

- `empty_origin_shortcut_wrong`: the real empty segment between exchanged cells (10,0),(11,0) has empty box. Its reconstructed curve has box [9,12] × [−1,1]. Adding the origin point changes that box.
- `omitted_exchanged_cells_wrong`: exchange the four cells (0,0),(1,0),(0,1),(1,1) in the old configuration obtained by switching those cells in blank. The new configuration is blank. The NE unit loop has box [0,1]²; independent actual arc enumeration proves all its cells are in F. Every surviving segment in its skeleton component has empty unchanged-cell support, so any segment-only hull is empty and incorrect.
- `all_exchanged_cells_wrong`: adding both separated exchanged cells to the first actual curve extends its xmax from 1 to 4, although the second cell's arcs lie on a different affected curve.
- `same_cell_distinct_arcs`: the NE and SW new arcs at (0,0) in the shared case are distinct, have the same cell coordinate and lie on distinct curves. Both actual supports contain (0,0); `shared_boxes_distinct` verifies different boxes. Identifying the two arcs before assigning components therefore loses essential information.

## Reconstruction and proof dependency diagram

```mermaid
flowchart TD
  Inputs["Old T, finite F, proved termination input h"] --> S["B1 S-edges ↔ actual residual segments"]
  Inputs --> R["B1 R-edges = switched local pairings"]
  S --> Beta["First-return traces → unchanged arc cells → beta(s)"]
  R --> Arc["Distinct actual new arcs at F → cell contributions"]
  Inputs --> B2["B2 reconstruction bijection C ↔ Gamma(C)"]
  B2 --> Actual["Independent actual new-curve arc support"]
  S --> Paths["B2 finite-path decomposition and connectivity"]
  R --> Paths
  Actual --> Decomp["Proved exact arc decomposition; then cell projection"]
  Paths --> Decomp
  Beta --> Finite["Derived finite affected support"]
  Arc --> Finite
  Decomp --> Finite
  Beta --> Hull["Hull of C's S-segment boxes and R-arc cell boxes"]
  Arc --> Hull
  Finite --> CurveBox["Exact actual curve box"]
  Decomp --> Equality["Leastness + uniqueness → exact box equality"]
  Hull --> Equality
  CurveBox --> Equality
```

## Kernel dependencies and scope

The transitive dependencies of `arc_decomposition`, `support_decomposition`, `affected_support_finite`, `skeletonBox_exact` and `bounding_box_reconstruction` are exactly `propext`, `Classical.choice`, `Quot.sound`. These are standard Lean foundations, not mathematical hypotheses. The complete namespace audit and proof-source scan exclude custom assumptions and proof placeholders. Inspect [kernel_axiom_audit.txt](kernel_axiom_audit.txt), [theorem_statements.txt](theorem_statements.txt) and [verification_log.txt](verification_log.txt).

This establishes the cell-support/box portion of MECHANISM §12gj v2 S1/S1′ and the corrected referee report's box reconstruction. §12gm P1(ii)'s port decorations motivate the equivalent endpoint hull; its two-orbit reduction remains A/B2. C1 does not prove the additional single-Q-orbit decorated-box formula or interval permutation factorisation. The warning in §12gm P4 about shared F-cells is represented explicitly by distinct arc identities and the shared example.

No new ambiguity or additional reconstruction hypothesis was found. Continuous planar embeddings, Jordan properties, physical-square/continuous-arc box equivalence, planarity-based containment or separation, finite rotor-support closure, LLRR-specific origin/Born° identification, population and diameter-bin identities, join/split counts, scaling and dynamics remain unformalised. The original mixed midpoint wording and Born conventions remain the previously documented reference discrepancies; the corrected cell-side half-edge convention governs all delivered proofs.
