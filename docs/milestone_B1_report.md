# Milestone B1 — geometry and segment extraction

Date: 2026-10-11. **B1-A through B1-G complete; the delivered proofs are accepted by Lean.**
The construction of S assumes eventual return explicitly. Local geometry proves the
matching properties and the correspondence with actual surviving components. B2 and C
have not been started.

This is the historical B1 report. B2 was subsequently completed in
[milestone_B2_report.md](milestone_B2_report.md); the shared verification evidence now
covers A, B1 and B2, while the counts below record the B1 audit.

C1 cell-coordinate box reconstruction is subsequently recorded in [milestone_C1_report.md](milestone_C1_report.md); this report retains its historical verification counts.

## Files and dependencies

Eight modules were created:

| File | Content |
|---|---|
| `TurmiteLean/FiniteCardinality.lean` | Bijection composition, finite numeric cardinalities, and the two-endpoints-per-matching-edge count |
| `TurmiteLean/Lattice.lean` | Integer cells, side reversal, crossing, adjacency, and exact doubled midpoint coordinates |
| `TurmiteLean/TruchetTiles.lean` | The two physical pairings, corner labels, switching, and checkerboard rotor table |
| `TurmiteLean/TilingConnectivity.lean` | Unrestricted infinite configurations and curve connectivity |
| `TurmiteLean/ExchangedCells.lean` | Finite exchanged cells, ports and counts, switching, affected/unaffected components |
| `TurmiteLean/SegmentExtraction.lean` | Termination, first return, reversal, residual connectivity, finite traces, and S |
| `TurmiteLean/GeometricSkeleton.lean` | Geometric segment classes and counts, R, and application of Milestone A |
| `TurmiteLean/GeometricExamples.lean` | Six actual geometric cases and a nontermination counterexample |

`TurmiteLean.lean` imports the new modules. `README.md` and the verification scripts
were extended. `scripts/generate_statement_checks.py` regenerates complete signatures;
`KernelAudit.lean` now enumerates every constant in the project namespace, including
generated constructors, instances and proof helpers. The A report has a historical-status
note; its mathematical results and original theorem names are preserved.

Created the B1 specification and this report; regenerated `theorem_statements.txt`,
`kernel_axiom_audit.txt` and `verification_log.txt`. Lean 4.34.1 / Lake 5.0.0-src+5045d00
and the standard library remain the only dependencies. No Mathlib or dependency change
was needed. All writes, builds and diagnostic files remained inside `turmite-lean/`.
Neither reference tree was modified.

## Definitions and assumptions

Cells are `Int × Int`, with north increasing y and east increasing x. Global half-edges
are the existing `HalfEdge Cell`; they retain both cell and side. Physical tile `neSw`
pairs N–E and S–W; `nwSe` pairs N–W and S–E. `Tile.corner` records the corresponding
opposite-corner quarter arcs. Analytic circle embeddings are not part of these definitions.

`Configuration := Cell → Tile` permits any assignment on the infinite lattice. Internal
and external connections are proved fixed-point-free involutions. `CurveConnected`
is the existing generated alternating-graph relation and is proved an equivalence
relation, without a finiteness or closure assumption.

`ExchangedCells` stores a list without repetitions, interpreted by membership;
`F.Port := HalfEdge F.CellIn`. `portProduct` is a bijection with `F.CellIn × Side`, and
`global` injects ports into global half-edge labels. The representation permits empty
and disconnected sets. `HasCardinality A n := Nonempty (Bijection A (Fin n))`, so counts
include explicit inverse laws, with uniqueness of numeric cardinality proved.

Let E be `cross`, I be `T.internal`, and A = E ∘ I. The trajectory from a port is
`Aⁿ(E(p))`. `FirstReturn T F p q n` requires this to equal q and all earlier trajectory
cells to lie outside F. Here n counts surviving internal arcs. n = 0 retains the direct
external edge between two distinct ports of adjacent exchanged cells.

`SurvivingConnected` independently deletes internal edges at F, retaining external
edges everywhere. `GeometricSegment T F` is a surviving connected-component class
containing a port. Components with no port are excluded from the segment count.

The only global input to S is

```lean
Terminates T F := ∀ p : F.Port,
  ∃ n, F.Contains (trajectory T (F.global p) n).cell
```

This assumes eventual return only. Endpoint distinctness, uniqueness, reversal,
finiteness of the surviving component and its two-endpoint property are derived.
The stronger sufficient condition is

```lean
AffectedOldFinite T F := ∀ p : F.Port,
  FinitePorts {h : LatticeHalfEdge // T.CurveConnected (F.global p) h}
```

`finite_affected_implies_termination` proves that condition suffices. The manuscript's
finite rotor-R support argument in THEOREM.md Step 2 supplies finiteness at its returns
(also MECHANISM §12gd A1). That dynamics/finite-support closure argument is a cited
mathematical input, not a Lean theorem or a project axiom. Only affected old components
need finiteness here; unrelated infinite components are allowed. R, port counts and the
general connectivity model require no global closure condition.

## Principal accepted statements

Names below have the indicated namespace prefix. T is a configuration, F is a finite
exchanged-cell set, and `termination : Terminates T F` wherever used. The generated
[theorem signatures](theorem_statements.txt) give every declaration's full parameters,
including all supporting theorems.

### Lattice and tiles

In `TurmiteLean`, and in its `Side`, `Tile` and `Configuration` namespaces as written:

```lean
Side.opposite_involutive (s : Side) : s.opposite.opposite = s
cross_involutive (p : LatticeHalfEdge) : cross (cross p) = p
adjacency_symmetric {c d : Cell} : Adjacent c d → Adjacent d c
shared_midpoint_distinct_labels (p : LatticeHalfEdge) :
  midpoint (cross p) = midpoint p ∧ cross p ≠ p
Tile.mate_involutive (t : Tile) (s : Side) : t.mate (t.mate s) = s
Tile.mate_ne (t : Tile) (s : Side) : t.mate s ≠ s
Tile.unique_partner (t : Tile) (s : Side) :
  ∃ r, t.mate s = r ∧ ∀ r', t.mate s = r' → r' = r
Tile.pairings_distinct (s : Side) : Tile.neSw.mate s ≠ Tile.nwSe.mate s
Tile.noncrossing_partner (t : Tile) (s : Side) : t.mate s ≠ s.opposite
Tile.partner_same_corner (t : Tile) (s : Side) : t.corner (t.mate s) = t.corner s
Tile.rotor_switch_table (colour : Bool) (r : Rotor) :
  Tile.ofRotor colour (Tile.switchRotor r) = (Tile.ofRotor colour r).switch
Configuration.curve_equivalence (T : Configuration) : Equivalence T.CurveConnected
```

`Tile.matching` and `Configuration.internalMatching` construct actual perfect matchings
using those accepted proofs. Rotor L selects `neSw` on even cells and `nwSe` on odd cells;
rotor R selects the other state. Colour is `(x+y)%2`. This is THEOREM.md Step 2's exact table.

In `TurmiteLean.ExchangedCells`:

```lean
port_cardinality (F : ExchangedCells) : HasCardinality F.Port (4*F.size)
unchanged_off_set (F : ExchangedCells) (T : Configuration) (c : Cell)
  (h : ¬ F.Contains c) : F.switchConfiguration T c = T c
switchConfiguration_involutive (F : ExchangedCells) (T : Configuration) :
  F.switchConfiguration (F.switchConfiguration T) = T
affected_iff_meets (F : ExchangedCells) (T : Configuration) (c : T.CurveComponent) :
  F.Affected T c ↔ ∃ h : LatticeHalfEdge,
    F.Contains h.cell ∧ T.curveComponent h = c
```

`Unaffected` is the negation of `Affected`. For B2 the latter is applied to T_new, and
means precisely the new curve components intersecting F.

### Segment extraction

In `TurmiteLean.SegmentExtraction`:

```lean
finite_affected_implies_termination : AffectedOldFinite T F → Terminates T F
firstReturn_exists (termination : Terminates T F) (p : F.Port) :
  ∃ q n, FirstReturn T F p q n
firstReturn_unique {p q r : F.Port} {n m : Nat}
  (h : FirstReturn T F p q n) (k : FirstReturn T F p r m) : n = m ∧ q = r
firstReturn_ne {p q : F.Port} {n : Nat}
  (h : FirstReturn T F p q n) : q ≠ p
firstReturn_symm {p q : F.Port} {n : Nat}
  (h : FirstReturn T F p q n) : FirstReturn T F q p n
firstReturn_trace_iff {p q : F.Port} {n : Nat}
  (h : FirstReturn T F p q n) (r : LatticeHalfEdge) :
  SurvivingConnected T F (F.global p) r ↔ OnTrace T F p q n r
firstReturn_component_finite {p q : F.Port} {n : Nat}
  (h : FirstReturn T F p q n) :
  FinitePorts {r : LatticeHalfEdge // SurvivingConnected T F (F.global p) r}
firstReturn_two_ports {p q : F.Port} {n : Nat}
  (h : FirstReturn T F p q n) (r : F.Port) :
  SurvivingConnected T F (F.global p) (F.global r) ↔ r = p ∨ r = q
endpoint_involutive (termination : Terminates T F) (p : F.Port) :
  endpoint T F termination (endpoint T F termination p) = p
endpoint_ne (termination : Terminates T F) (p : F.Port) :
  endpoint T F termination p ≠ p
empty_segment (p q : F.Port) (h : cross (F.global p) = F.global q) :
  FirstReturn T F p q 0
```

First return is obtained by the proved least-natural-number principle. Reversal uses
Milestone A's `power_segment_power`; endpoint distinctness uses `power_ne_segment` on
the external matching. Neither conclusion is assumed. `OnTrace` comprises both ports
and both half-edges of each of the n surviving arcs. Its closure under precisely the
retained connections proves the entire residual component is that finite trace, ruling
out merging, additional endpoints and unnoticed branches.

`endpoint` uses classical choice from a proved, unique first return. `matching` builds S
with the derived involution and fixed-point-free proofs. `surviving_ports_iff` states
that surviving connectivity of two ports is exactly equality or the S relation.

### Actual segment classes, counts and R

In `TurmiteLean.SegmentExtraction`:

```lean
unique_geometric_segment (p : F.Port) :
  ∃ c : GeometricSegment T F,
    survivingComponent T F (F.global p) = c.val ∧
    ∀ d : GeometricSegment T F,
      survivingComponent T F (F.global p) = d.val → d = c
geometric_segment_two_ports (termination : Terminates T F) (c : GeometricSegment T F) :
  ∃ p q : F.Port, q ≠ p ∧ ∀ r : F.Port,
    survivingComponent T F (F.global r) = c.val ↔ r = p ∨ r = q
segmentEdgeBijection :
  Bijection (matching T F termination).Edge (GeometricSegment T F)
segment_edge_cardinality : HasCardinality (matching T F termination).Edge (2*F.size)
geometric_segment_cardinality (termination : Terminates T F) :
  HasCardinality (GeometricSegment T F) (2*F.size)
```

Component-class uniqueness alone needs no termination. Finiteness, two distinct ports,
the S-edge bijection and the segment count do. The bijection compares independently
defined surviving-component classes with matching edges. It does not define geometric
segments to be S-edges. Empty segments are included in the same proofs.

In `TurmiteLean.GeometricSkeleton`:

```lean
repairing_involutive (p : F.Port) : repairingMate T F (repairingMate T F p) = p
repairing_ne (p : F.Port) : repairingMate T F p ≠ p
repairing_is_new_arc (p : F.Port) :
  F.global ((repairingMatching T F).mate p) =
    (F.switchConfiguration T).internal (F.global p)
repairing_edge_cardinality : HasCardinality (repairingMatching T F).Edge (2*F.size)
skeleton_finite_cycles (termination : SegmentExtraction.Terminates T F) (p : F.Port) :
  Nonempty ((graph T F termination).AlternatingCycle p)
skeleton_orbit_pair_bijection (termination : SegmentExtraction.Terminates T F) :
  Bijection (graph T F termination).Component (graph T F termination).OrbitPair
```

`repairingMate` retains the cell and uses `(T cell).switch.mate` on its side.
`repairingMatching` needs no termination. `graph` instantiates the existing
`AlternatingGraph` with the extracted S and physical R; the final two declarations
apply A's cycle and unordered-orbit-pair results directly. The general matching count
is proved using a bijection `M.Edge × Bool ↔ P` and uniqueness of finite cardinality.

## Geometric examples and counterexample

All names in this section have prefix `TurmiteLean.GeometricExamples`. `blank` is the
all-rotor-L checkerboard tiling. `blank_period_four` symbolically proves
`blank.curveGraph.power 4 p = p` for every global half-edge. Consequently
`blank_trajectory_three` reaches `blank.internal p`, and `blank_terminates F` proves
eventual return for any finite F. These examples have a proved global period identity,
not a supplied closure hypothesis.

| Case | Exchanged cells | Geometric result | Main declarations |
|---|---|---|---|
| Empty | ∅ | Zero segments, for any configuration; return condition is vacuous | `empty_terminates`, `empty_segments` |
| Singleton | {(0,0)} | Two segments; each first return has three surviving arcs and pairs sides as the old origin tile | `single_segments`, `single_blank_return`, `single_extracted` |
| Adjacent | {(0,0),(1,0)} | Four segments; E of the first cell and W of the second form a zero-arc segment and remain distinct | `adjacent_segments`, `adjacent_empty_segment`, `adjacent_empty_endpoints_distinct`, `adjacent_extracted_empty` |
| Separated | {(0,0),(4,0)} | Four segments; every witnessed first return has positive length | `separated_segments`, `separated_no_empty`, `separated_positive_length` |
| Multiple clusters | {(0,0),(1,0),(4,0),(8,0)} | Eight segments; the only adjacencies within F are (0,0)↔(1,0), so the other two cells are isolated clusters | `cluster_segments`, `cluster_adjacency` |
| Shared S/R edge | {(0,0)}, old origin tile switched from blank | Two segments; S(p)=R(p) for every port; each skeleton component has two ports and distinct tagged parallel edges | `shared_returns`, `shared_terminates`, `shared_extracted_edge`, `shared_skeleton_two_ports`, `shared_parallel_edges` |

For the shared case, `shared_new_blank` proves the new tiling is exactly blank. Return
traces are calculated from that actual old configuration, not from arbitrary matchings.
The finite cell lists, concrete side cases and the first-return steps at indices 0, 1, 2
are checked by standard `decide`; symbolic period-four arithmetic uses trusted `omega`.
Segment counts then follow from the general geometric theorem. The shared skeleton
classification applies A only after the geometric extraction has been proved.

`uniform := fun _ => Tile.neSw` supplies a valid infinite-tiling counterexample.
`uniform_trajectory_positive` proves the trajectory from the origin's east port always
has x ≥ 1. `uniform_not_terminates` proves

```lean
¬ SegmentExtraction.Terminates uniform single
```

Thus the unrestricted assertion that every port returns is false. The correction is
the explicit eventual-return condition, justified in the manuscript's setting by its
finite affected old curves. No claim that arbitrary tilings supply S is made.

## Verification and kernel dependencies

Every substantial module was compiled directly and built through Lake. Final
verification is reproducible with `sh scripts/verify.sh`; the complete evidence is
in [verification_log.txt](verification_log.txt). All A and B1 modules, the preserved
Basic scaffold, the library root and both inspection scripts compile. The final build
has 16 successful jobs.

The [kernel audit](kernel_axiom_audit.txt) enumerates every project-namespace constant
and checks its transitive dependencies. Only `propext`, `Classical.choice` and
`Quot.sound` occur. S and the geometric segment-edge bijection use these standard Lean
foundations; R's involution and fixed-point-free proofs use no axioms. No custom
mathematical axioms, proof placeholders, native evaluation tactics, unsafe declarations
or implementation overrides occur in the proof sources. Classical choice selects
proved endpoints/representatives; it does not supply a matching hypothesis.

The final audit passes for **825 project constants**, and full signatures are recorded
for **317 named declarations**. The source scan passes for all 17 Lean files. The audit
includes compiler-generated constants as well as authored definitions and theorems.

## Source discrepancies and B2 obligations

The corrected half-edge convention in MECHANISM §12gj v2 and §12gk, supported by the
referee3 report §2, supersedes the blind derivation's midpoint ports. Shared boundary
positions are not quotiented together. Empty segments are retained, yielding 4|F|
ports and 2|F| segments. The old midpoint convention's internal-cycle correction term
is absent. The §12gj heading still says version 1, while its body has the v2 repair.
Its mixed wording involving ports and internal midpoints is represented here entirely
by half-edge connectivity.

The later §12gm entry/exit refinements do not alter these unoriented B1 statements.
No frozen orientation, origin marker, assumption that F lies on one distinguished old
curve, or empirical lap census is required for the B1 construction. B1 proves the
combinatorial model's connectivity statements; analytic planar embedding and simple
Jordan curves are not kernel-certified here. There is no unresolved geometric-model
ambiguity after adopting the corrected convention. Finite-support closure is established
in the cited manuscript but remains to be formalised separately.

The proposed B2 target, stated only in prose/specification, is

```lean
Bijection (GeometricSkeleton.graph T_old F termination).Component
  (F.AffectedComponents (F.switchConfiguration T_old))
```

B2 must prove that traversing new internal arcs and surviving segments preserves and
reflects skeleton connectivity, and that every new component meeting F is represented.
Unaffected infinite or finite components are outside that target. No such reconstruction
map or theorem has been implemented in B1. Identifying affected components with
Born° and the distinguished origin curve requires additional LLRR hypotheses and a
separate empty-F/origin treatment. Boxes, bins, population identities and C remain
outside this milestone.

## Mathematical dependency diagram

```mermaid
flowchart TD
  A1["A: perfect matchings and quotient edges"] --> Count["FiniteCardinality: edge count"]
  A4["A: reflection identity and orbit separation"] --> Extract["First return: finite trace, reversal, distinct endpoints"]
  L["Lattice + exact physical tiles"] --> Global["Unrestricted infinite curve connectivity"]
  L --> F["Finite exchanged ports: 4|F|"]
  Global --> Finite["Optional hypothesis: affected old components finite"]
  Finite --> Return["Proved eventual return"]
  Return --> Extract
  F --> Extract
  Extract --> S["Extracted perfect matching S"]
  S --> Seg["Actual surviving segments = S-edges: 2|F|"]
  Count --> Seg
  F --> R["Switched local matching R: 2|F|"]
  L --> R
  Count --> R
  S --> Skeleton["GeometricSkeleton: existing AlternatingGraph"]
  R --> Skeleton
  A3["A: finite alternating cycles and orbit pairs"] --> Applied["Finite skeleton cycles and component/orbit-pair bijection"]
  Skeleton --> Applied
  Skeleton -. "future B2 proof required" .-> B2["Affected components of the new tiling"]
```
