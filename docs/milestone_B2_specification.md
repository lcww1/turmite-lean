# Milestone B2 specification

## Sources and unchanged definitions

Reviewed MECHANISM §§12gj v2, 12gk, 12gl, 12gm; THEOREM.md Step 2;
the referee3 blind derivation and report; the A mathematical specification and report;
and the B1 specification and report. The corrected half-edge convention is authoritative:
an internal midpoint between exchanged cells still has two distinct labelled ports and
a zero-arc surviving segment. The midpoint-port model and its internal-cycle correction
are superseded. The §12gj version-1 heading and mixed midpoint/port wording do not change
its corrected port-level statement. The later interval representation is outside B2.

All A and B1 definitions and theorem statements are retained. In particular the source
and target quotients are independently defined: skeleton components use finite paths in
the existing `AlternatingGraph`; new curve components use elementary connections in the
infinite lattice. `Affected` means a curve component contains a port whose cell lies in F.

## Hypotheses and target

Let T be any configuration, F any `ExchangedCells`,
`termination : SegmentExtraction.Terminates T F`, T_new = `F.switchConfiguration T`,
and G = `GeometricSkeleton.graph T F termination`. No connectedness, planarity,
distinguished origin, global finiteness, orientation or dynamics hypothesis is proposed.

The principal port statement is

```lean
G.Connected p q ↔ T_new.CurveConnected (F.global p) (F.global q)
```

The principal reconstruction object is an actual bijection, with both inverse laws:

```lean
Bijection G.Component (F.AffectedComponents T_new)
```

The corollary from `AffectedOldFinite T F` uses the B1 proof
`finite_affected_implies_termination`; it does not supply another reconstruction
assumption. THEOREM.md Step 2 provides the manuscript's sufficient closure condition.
Its finite-support closure argument remains mathematical background rather than a newly
assumed or newly proved Lean theorem in B2.

## Proof obligations fixed before implementation

Forward connectivity: induct on surviving paths to transport them into T_new, using
unchanged internal arcs outside F and unchanged external edges. S is a witnessed
surviving path by B1; R is precisely a new internal arc by `repairing_is_new_arc`.
Induct on skeleton paths to obtain new-curve paths, including zero-arc S edges.

Reverse connectivity: maintain along an arbitrary finite new-curve path from p the
invariant that its current global half-edge r is surviving-connected to some port a
already skeleton-connected to p. External steps and internal steps outside F extend
the residual tail. At an internal step in F, r is itself a port; B1's
`surviving_ports_iff` reduces the tail to equality or an S edge, then the new internal
step supplies R. At the final port, reduce the remaining tail the same way. This is a
proved finite-path decomposition, not an assumed path correspondence.

Coverage of affected new components follows from the existing `Affected` definition.
Map a port to the new curve component containing its global label. Port connectivity
equivalence proves the map descends to the skeleton quotient and is injective.
Coverage supplies an inverse by choosing a port representative; independence and
both inverse laws must be proved. The A orbit-pair result is then composed with this
bijection; it is not reproved.

## Unaffected components

Introduce `F.UnaffectedComponents T` as the subtype using the existing `Unaffected`
predicate. An unaffected curve class contains no half-edge at F. Prove that finite
paths starting in such a class use unchanged internal arcs and identical external
edges; the old and new connected half-edge sets coincide. Derive that the class is
unaffected on both sides and construct a bijection between the two unaffected
component subtypes. This extension must require neither termination nor finiteness,
and must support doubly infinite curves.

## Examples, empty sets and parallel edges

Reuse all six B1 geometric configurations and their proved extraction hypotheses.
For F empty, prove both the skeleton component type and affected new component type
are empty, not merely equinumerous by a vacuous port theorem. For adjacent cells, the
retained empty S edge connects the two labelled boundary ports in both models.
Disconnected and separated F require no new assumption. The shared S/R case has two
tagged edges between the same two ports, forming one skeleton component and one
actual affected new curve. Establish exact counts for the concrete finite port
classifications where feasible, then transfer counts by the reconstruction bijection.

## Established facts versus obligations and scope

A and B1 provide the matching, residual-segment and quotient lemmas, not the B2
connectivity equivalence or reconstruction theorem. The new statements above are proof
obligations; no axiom or hypothesis equivalent to them will be introduced. Verification
must include direct Lean compilation, Lake builds, the expanded namespace dependency
audit and regenerated full signatures.

B2 certifies the corrected structural reconstruction portion of §12gj S1 and its
connection to §12gm P1. Identifying affected components with Born° plus the designated
origin component is a separate dynamics claim. Bounding boxes, bins, join/split
identities, interval factorisation, scaling laws, LLRR dynamics and Milestone C are
outside this task.

## Completed verification status

The proof obligations above are now established. The port equivalence is
`ReconstructionConnectivity.skeleton_connected_iff_new_curve_connected`; the principal
object is `Reconstruction.reconstructionBijection`. `reconstruction_of_finite` is the
manuscript-hypothesis corollary and `affectedOrbitPairBijection` is the composition with A.
`unaffected_connected_iff` proves equality of the reachable global half-edge sets, and
`unaffectedBijection` proves the unaffected component correspondence without termination.
All six geometric examples have equal exact skeleton/affected counts: 0, 1, 1, 2, 3, 2.
No additional mathematical hypothesis was introduced; see the B2 report and generated
verification evidence for complete statements and dependencies.
