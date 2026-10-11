# Milestone C1 specification

Fixed after the preliminary geometry review and before implementation, 2026-10-11.

The adopted box is the exact hull of integer coordinates of arc-supporting cells (Convention A in the task). Inclusive census widths are coordinate spans plus one; physical squares and continuous quarter circles are not the objects boxed here. See milestone_C1_geometry_review.md for source evidence and resolved distinctions.

## Definitions and inputs

Use only T : Configuration, F : ExchangedCells and h : SegmentExtraction.Terminates T F. Write T_new = F.switchConfiguration T, G = GeometricSkeleton.graph T F h. All existing A/B1/B2 objects and statements are preserved.

A nonempty rectangle has four integer extrema and proofs of their ordering. Optional rectangles distinguish empty support from every nonempty rectangle, including a singleton at the origin. Hull is the least containing rectangle. Finite hulls must be invariant under equivalent enumerations, not just lists with no duplicates.

An internal arc is an edge of the actual configuration's internal perfect matching, so its two endpoint labels describe one arc and the cell's other arc stays distinct. Its cell and curve class descend to that quotient. Actual curve support is independently defined as the cell projection of internal arcs whose class is that curve.

Segment support consists of internal arcs outside F whose endpoints lie in the existing residual component s. The segment is not redefined as its endpoints. The finite first-return trace must enumerate this support exactly; reversal/trace connectivity must prove orientation independence. A zero-length first return has empty support and empty box.

Each R-edge maps to its actual new internal arc at its exchanged cell. Its skeleton class is independent of its endpoint. Every such arc belongs to exactly one reconstructed class; different arcs of a cell may belong to different classes. Segment membership in C is induced by its S-edge, via B1's segmentEdgeBijection.

## Principal obligations

For every C : G.Component, independently defined actual arcs of Gamma(C), the value of B2's reconstructionBijection, equal the union of its unchanged residual-segment arcs and its exchanged R-arcs. Both directions must use actual connectivity. The reverse outside-F direction uses B2 new_path_decomposition. Projecting this equality gives exact support equality. Finiteness follows from finite F and the proved finite traces.

The principal box theorem is `BoundingBoxReconstruction.bounding_box_reconstruction`: the actual finite support box of Gamma(C) equals the finite hull of its segment boxes and singleton boxes of its exchanged-arc cells. Hull leastness proves equality, hence equality of every optional coordinate extremum. No hypothesis asserting decomposition, box equality or finite affected new curves is allowed.

Prove enumeration invariance (including replacing F by an extensionally equal list), orientation independence, and the empty/shared/disconnected cases. Verify the six existing B1/B2 configurations and the four shortcut counterexamples against actual geometric extraction/reconstruction. Finite example enumerations must have proved support membership, not merely assigned decorations.

## Verification and scope

Compile each substantial module directly and run lake build. Extend the complete module verification list; regenerate signatures and the transitive namespace axiom audit, restricted to standard Lean foundations. Run scripts/verify.sh. No dependencies are planned beyond Lean/Std.

Deliver geometry review, specification, report, a reconstruction diagram, updated README and reproducible evidence. Do not begin C2, dynamics, interval factorisation or analytic planar geometry. Historical milestone reports receive only brief cross-references. Definitions introduced, manuscript assumptions, kernel-accepted conclusions and remaining claims must remain distinct.

## Completed verification status

All stated C1 obligations are accepted by Lean. The principal theorem uses `skeletonBox`, an exact finite hull over actual S-edges via B1's geometric-segment bijection and actual R-arcs via the proved embedding. `arc_decomposition`, `support_decomposition` and `every_affected_support_finite` establish its independently defined support foundation. Empty/orientation results, all six boxes, four shortcut counterexamples and exchanged-list enumeration invariance are proved.

The complete verification script succeeds: 1,198 audited constants, 548 named signatures, 28 scanned Lean source files and 27 successful Lake jobs. The principal theorem depends transitively only on `propext`, `Classical.choice`, `Quot.sound`. The report contains exact definitions, assumptions, theorem statements, examples, source correspondence and remaining scope. C2 and analytic arc embeddings were not begun.
