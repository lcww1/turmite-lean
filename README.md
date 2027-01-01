# TurmiteLean

Lean 4 formalisation of the Truchet re-gluing skeleton.
Milestones A, B1, B2, C1 and C2 are complete. The root build uses only Lean 4.34.1 and its standard library. Studies with separate toolchains document their own dependencies.

The initial programme is closed within its finite affected-component scope. The closure
audit records the verified baseline, manuscript correspondence and remaining interpretation gaps:

* [Closure report](/Users/liamwelsh/Claude/turmite-lean/docs/initial_programme_closure_report.md)
* [Manuscript correspondence](/Users/liamwelsh/Claude/turmite-lean/docs/manuscript_lean_correspondence.md)
* [Formal theorem catalogue](/Users/liamwelsh/Claude/turmite-lean/docs/formal_theorem_catalogue.md)
* [Reconciliation issues and unapplied proposals](/Users/liamwelsh/Claude/turmite-lean/docs/reconciliation_issues.md)
* [Closure verification log](/Users/liamwelsh/Claude/turmite-lean/docs/closure_verification_log.md)

```sh
lake build
sh scripts/verify.sh
```

The reconstruction result is `TurmiteLean.Reconstruction.reconstructionBijection`:
the geometric skeleton's components correspond bijectively to the new tiling's curve
components meeting the exchanged cells. Its only inputs are an old configuration, a
finite exchanged-cell set, and B1's explicit termination condition. The stronger
`skeleton_connected_iff_new_curve_connected` proves exact connectivity of all ports.
`unaffectedBijection` preserves every unaffected component without a termination or
finiteness hypothesis. Exact reconstruction examples have 0, 1, 1, 2, 3 and 2 components.

C1's `TurmiteLean.BoundingBoxReconstruction.bounding_box_reconstruction` proves exact
bounding-box reconstruction from surviving segment boxes and the cells of the particular
new arcs in each skeleton component. Its only mathematical inputs are the old
configuration, finite exchanged set and B1 termination. Actual arc support is defined
independently; its decomposition and finiteness are proved. Boxes use integer extrema
of arc-supporting cell coordinates, following the manuscript and referee code. Empty
segments have empty support and box. All six examples and four shortcut counterexamples
are kernel checked; the examples include independent actual-new-arc enumerations.

C2's `TurmiteLean.JoinSplitIdentity.endpoint_identity_nat` proves
`finalCount + joinCount = initialCount + splitCount` for actual sequential cell switches.
Every stage counts all curves meeting the full exchanged set F. The frozen segment
matching and current local tile pairings reconstruct actual intermediate connectivity.
A split is defined by opposite-side curve connectivity, and the checkerboard orientation
proves that each cell switch changes the count by exactly one. Abstract neutral switches
are possible and are checked separately; Truchet geometry excludes them under termination.
The integer difference and, separately, the individual event totals are order independent.
All six geometric cases have exact intermediate counts. Two orders of the same example
give 2→3→2 and 2→1→2, each with one join and one split.

Milestone A's `TurmiteLean.AlternatingGraph.componentOrbitPairBijection` gives a bijection
between connected components and unordered pairs of distinct Q-orbits exchanged
by S, where Q = S ∘ R. It includes a shared S/R edge as two distinct parallel edges.
`component_alternating_cycle` proves that finite components are alternating cycles.

B1 constructs the segment matching from an actual infinite lattice tiling and a finite
exchanged-cell set, under an explicit eventual-return condition. Finiteness of the old
components meeting the exchanged cells implies that condition. Endpoint uniqueness,
reversal, absence of fixed endpoints, and exactly two ports per surviving segment are
proved. The port count is 4|F|; surviving segments and switched local pairing edges both
number 2|F|, including empty segments between adjacent exchanged cells.

Geometric examples cover empty, singleton, adjacent, separated and disconnected sets,
plus a shared S/R edge. A proved infinite-tiling counterexample shows why eventual return
cannot be assumed for arbitrary configurations.

* [Mathematical specification](docs/mathematical_specification.md)
* [Milestone A report](docs/milestone_A_report.md)
* [B1 geometric specification](docs/milestone_B1_specification.md)
* [B1 verification report and dependency diagram](docs/milestone_B1_report.md)
* [B2 reconstruction specification](docs/milestone_B2_specification.md)
* [B2 verification report and dependency diagram](docs/milestone_B2_report.md)
* [C1 preliminary geometry review](docs/milestone_C1_geometry_review.md)
* [C1 specification](docs/milestone_C1_specification.md)
* [C1 verification report and reconstruction diagram](docs/milestone_C1_report.md)
* [C2 preliminary specification](docs/milestone_C2_specification.md)
* [C2 join–split report and dependency diagram](docs/milestone_C2_report.md)
* [Full Lean theorem signatures](docs/theorem_statements.txt)
* [Kernel axiom dependencies](docs/kernel_axiom_audit.txt)

Ports follow the corrected cell-side half-edge convention. LLRR dynamics, finite-support
closure, analytic curve embeddings, interval factorisation, origin-adjusted population identities and
scaling laws remain unformalised.
Reference trees remain read-only.

## Highway exclusions by face parity

[When the prefix price equals one](studies/face-parity/equality) extends Josh Miller’s homing argument to the equality case. A square-root distance bound excludes highways for 80 literal words in Lean, including 70 previously open blank starts.

[360 literal exclusions](studies/face-parity/atlas) transfer Josh Miller’s logarithmic room bound to the Atlas head path in Lean. These include 134 previously open blank starts through length 16.

[How long does it take a homing ant to reach a new room?](studies/face-parity/DECAY.md) combines Josh Miller’s room cuts with the face reserve. The short proof bounds home time and distance without additive error for 80 mirror pairs through length 16. A second Lean proof uses Miller’s main tables to remove the additive distance term across his full blank-board class, including RRRLL.

[Proof, exact words and verification](studies/face-parity/README.md) for 21 blank starts and their reflections. The starting room is occupied for at least 1/15 of every prefix for the thirteen catalogue words and at least 1/16 for eight additional words. This rules out nonzero translating tails even for positions alone.
