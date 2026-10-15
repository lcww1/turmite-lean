# Phase III D5b.2 — Physical routing incidence

D5b.2 implements the approved H_route/N4 specification on the fixed full-F interval carrier. Physical adjacency and finite-walk connectivity are defined before, and independently of, the native current permutation orbit relation. The new proofs establish their equivalence, explicit inverse quotient maps and the actual-curve reconstruction bridge. The existing extraction termination hypothesis suffices; outside-F agreement is needed only for the actual-curve bridge.

## 1. Deliverables and preservation boundary

New mathematical sources are [RoutingHypergraph.lean](../TurmiteLean/Phase3/RoutingHypergraph.lean) and [RoutingHypergraphExamples.lean](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean). The Phase III [aggregate](../TurmiteLean/Phase3/All.lean) adds just these two imports after its unchanged D5b.1 imports. The new [D5b.2 verifier](../scripts/phase3/verify_D5b2.py) audits the extended aggregate; [verify_phase3.sh](../scripts/verify_phase3.sh) now selects that verifier. Its milestone comment changes correspondingly.

These two existing-file updates are explicitly authorised by the D5b.2 prompt's verification/deliverable sections. Their exact original and revised bytes are checked through the new preservation manifest. The two D5b.1 mathematical modules, its report and all historical evidence remain unchanged. The D5b.1 Python verifier, Phase III kernel probe, archived scripts and frozen inventories also remain unchanged; the new verifier reuses their parsing/preservation helpers without invoking a historical writer.

Preflight confirmed branch `phase3-D5-attachments-spec`, HEAD `e6121550c13ce1729e5210407831416f4d57f4ba`, both annotated release tags, index, tracked files and all 101 expected untracked approved files. The manifest froze 972 existing project files: 871 committed files plus those 101 approved untracked files. The existing Phase III baseline audit ran with fresh ignored output:

```sh
sh scripts/verify_phase3.sh --out .lake/phase3_D5b1/D5b2_preflight_audit
```

It passed all 14 commands and its nested 59-command archived audit before implementation began. This used the then-current D5b.1 wrapper and verifier, preserving its 72 named declarations, 55 theorems, 78 Phase III records and 2,192 combined records. No historical output destination was used. Fresh D5b.2 probes and temporary work now reside in ignored `.lake/phase3_D5b2/`; durable evidence resides in `docs/phase3_D5b2_evidence/`.

## 2. Independent physical carriers

Fix arbitrary `T : Configuration`, finite duplicate-free `F : ExchangedCells`, `h : SegmentExtraction.Terminates T F` and arbitrary current `U : Configuration`. Write S for the old extracted segment matching and R_U for `SequentialRepairing.localMatching U F`. The definitions are:

| Carrier or map | Exact construction |
|---|---|
| `RouteVertex T F h` | `Phase2.Interval T F h = S.Edge`, retaining every surviving interval |
| `RouteEdge U F` | `R_U.Edge`, the actual local-pairing edge quotient |
| `RouteDart F` | `F.Port`, retaining physical cell and boundary side |
| `routeVertexOf T F h p` | `S.edge p` |
| `routeEdgeOf U F p` | `R_U.edge p` |
| `RouteIncidence T F h U J a` | `∃ p, routeVertexOf p = J ∧ routeEdgeOf p = a` |

In particular, edges are not unordered pairs of vertex labels. Distinct physical edges remain distinct when their vertex endpoint labels agree. Darts are not deduplicated by vertex, edge, shared midpoint or cell coordinate. An empty geometric segment still supplies one interval vertex with distinct canonical entry/exit ports.

`routeNormalize U F p` keeps an entry p and replaces an exit p by R_U(p). `old_pairing_flip` and physical matching involutivity prove entry status and invariance under R_U. `routeEdgeEntry` is its quotient lift, and `routeEdgeExit` is R_U applied to that canonical entry, with the archived exit subtype proof. `routeEdgeEntryBijection` gives an actual inverse pair between physical edges and entries.

The proof suite establishes that each physical edge has two distinct darts, one unique entry and one unique exit. `route_edge_darts_exact` characterizes every dart of the edge as exactly one of those two endpoints. `route_edge_incidences` represents both physical incidences; their vertices may coincide. `route_vertex_endpoints` reuses the canonical interval entry/exit identities and their distinctness; the archived unique-entry/unique-exit theorems continue to supply endpoint uniqueness. The finite cardinalities are kernel proved as `|vertices|=2|F|`, `|edges|=2|F|`, `|darts|=4|F|`, including F=∅.

## 3. Adjacency and finite walks

The definition is physically specified:

```text
RouteAdjacent A B :=
  ∃ p : F.Port, S.edge p = A ∧ S.edge (R_U.mate p) = B.
```

Neither successor, its iterates nor a native orbit predicate occurs in this definition. `route_adjacent_iff_physical_edge` proves the equivalent witness description with an actual `a : R_U.Edge` and two distinct darts p,q such that `R_U.edge p = a = R_U.edge q` and their vertex labels are A,B. Distinct darts allow a genuine loop when A=B. Keeping a and the darts retains parallel edge identities even though adjacency itself is a logical proposition.

This adjacency convention traverses the two distinct darts of an edge. A vertex's zero-step self-connectivity is supplied separately by the walk constructor. It therefore does not mistake a single dart at a non-loop edge for a one-edge loop. This is the prompt's port/mate adjacency convention, with the physical-edge equivalence explicitly proved.

`RouteConnected` is the independent inductive finite-walk relation:

```text
refl A : RouteConnected A A
step   : RouteConnected A B → RouteAdjacent B C → RouteConnected A C
```

Physical involutivity proves adjacency symmetry. Induction on finite walks proves transitivity and reversal, giving `routeSetoid`. `RouteComponent` is its quotient; `route_component_eq_iff` proves that equality of representative classes is precisely this independently constructed connectivity.

## 4. Principal equivalence and its separate directions

The principal theorem is:

```text
route_connected_iff_native (T F h U) (A B : Interval T F h) :
  RouteConnected T F h U A B ↔
    Phase2.CurrentIntervalOrbit T F h U A B
```

The forward proof first orients each actual physical edge by its unique entry dart. `route_entry_edge_successor` applies the frozen successor formula to prove

```text
π_U(S.edge p) = S.edge(R_U.mate p)       for p an entry.
```

For an exit dart, `route_physical_edge_native` orients its R_U mate instead and uses native symmetry to justify reversed traversal. `route_adjacent_native` transfers the physical witness to its endpoints. `route_connected_native` then extends the result along finite walks by native transitivity.

The converse is constructed independently. `route_successor_adjacent` supplies the actual physical edge at `intervalEnd J` for every step `J → π_U(J)`; the explicit edge/dart witness is available through the physical-edge equivalence. `route_power_connected` inducts on forward successor iterates. Given native witnesses `π_U^m(A)=π_U^n(B)`, `route_native_connected` concatenates A's forward path with the reverse of B's forward path to that common interval.

The theorem has no assumption that U agrees with T outside F. Its only geometric proof input is the existing h used to define the fixed interval carrier. There is no nonempty-F, positive segment length, marked curve, planar embedding or dynamics premise. Both definitions remain independent: the principal equivalence is a proved theorem, not a definition or a supplied field.

## 5. Quotients and actual reconstructed curves

`routeToOrbit` is a quotient lift of `J ↦ currentIntervalOrbitClass T F h U J`, with well-definedness supplied by the forward direction. `orbitToRoute` lifts `J ↦ routeComponent T F h U J`, using the converse direction. Quotient induction proves `route_orbit_left_inv` and `route_orbit_right_inv`. `routeOrbitBijection` packages these explicit inverse functions, and `route_orbit_representative` proves:

```text
routeOrbitBijection.toFun (routeComponent J) = currentIntervalOrbitClass J.
```

Only after that construction, `routeAffectedBijection` composes it with the frozen `currentIntervalOrbitReconstructionBijection`. Its exact additional hypothesis is `agree : SequentialRepairing.AgreeOutside T U F`. `route_affected_native_class` gives equality with that existing reconstructed-curve map at each representative, and `route_affected_representative` gives the underlying curve value:

```text
(routeAffectedBijection.toFun (routeComponent J)).val =
  U.curveComponent (F.global (intervalEnd T F h J).val).
```

No new reconstruction geometry is proved or assumed here. The result concerns actual physical routing components H_route. It makes no claim that H_site interaction blocks or H_piece companion-hypergraph components contain exactly one final curve. Those distinct objects remain outside this milestone.

## 6. Physical examples and provenance

All seven required controls are actual kernel theorems on archived Truchet configurations. No abstract incidence surrogate or fabricated matching table is used. The archived checkerboard `blank`, singleton, `sharedOld`, adjacent and separated exchanged sets supply termination/extraction certificates. Independently computed archived skeleton classifications and physical curve counts are reused, preserving their hypotheses and current/final configuration tags. Ordinary `decide` checks only finite concrete side/label tables and coordinates.

| Control | New theorem names and exact checked content |
|---|---|
| Empty F | `empty_carriers`, for arbitrary T,U: no darts, physical edges, vertices or routing components. |
| Singleton join | `singleton_join_connected` proves all pairs of the two displayed interval labels connected; `singleton_join_counts` proves one route component and one native orbit. The archived label-cover theorem covers the entire carrier. |
| Singleton split | `singleton_split_connected_iff` proves connectivity of Iᵢ,Iⱼ iff i=j; `singleton_split_counts` proves two route components and two native orbits. |
| Physical loop | `physical_loop i`: in the final shared-old example, the entry p and its actual R_U mate q are distinct physical darts with the same physical edge identity and the same interval vertex Iᵢ. That edge is retained. |
| Parallel physical edges | `physical_parallel_edges`: in the final blank join, the physical edges at the two entries are unequal, with incidences I₀→I₁ and I₁→I₀. They have the same unordered pair of vertices. `parallel_edge_count` proves two physical edges, while the route component count is one. |
| Adjacent empty interval | `adjacent_empty_routing`: the zero-step first return from `(1,0,W)` to `(0,0,E)` remains certified, those ports are distinct, its vertex is I₃, and actual-edge adjacency includes I₁→I₃ and I₃→I₂. |
| Separated sites | `separated_connected_iff` classifies every interval pair by the archived site label; `separated_distinct_components` separates explicit north-entry intervals at `(0,0)` and `(4,0)`; `separated_counts` proves two route components and native orbits. |
| Shared-cell negative | `shared_cell_negative` proves two actual U-arcs unequal, their cell coordinates equal, and their intervals disconnected in the final shared-old example. Here the generic D5b.1 `oldVisitArc` helper is instantiated at U, so the arc values are actual current U-arcs. |

The machine-readable [physical example results](phase3_D5b2_evidence/final/physical_example_results.json) retain the full audited types and provenance. Their seven groups combine join/split in one group; the table above separates those two behaviours for explanation.

The numeric route/native counts are transported through proved bijections from independently frozen **physical affected-curve counts**, via `final_route_cardinalities`. The helper's physical cardinality argument is supplied by `single_reconstruction_count`, `shared_reconstruction_count` or `separated_reconstruction_count`; it is never postulated. Exact connectivity classifications separately use the frozen concrete skeleton classifications, after the new general equivalence has been proved. Thus these controls do not assume their expected counts or merely apply a theorem to its own incidence definitions.

The loop in the split example is distinct from parallel edges in the join example. In the split, an S-edge and an R_U-edge share the same pair of ports, producing a loop on one interval vertex. In the join, two different R_U-edge identities connect two different interval vertices. Equality of physical cell coordinates establishes neither edge equality nor route connectivity.

No requested physical example required a substantial new extraction certificate. No supplementary abstract control was necessary. D5a's later interaction/box calculated controls are not claimed as new kernel certificates here.

## 7. Reproducible verification

Run the extended Phase III entry point:

```sh
sh scripts/verify_phase3.sh
# Optional isolated rerun:
sh scripts/verify_phase3.sh --out .lake/phase3_D5b2/review_audit
```

The new verifier compiles every nested Phase III module and the aggregate, runs the archived root `lake build`, captures every named declaration and generated constant type, and uses the unchanged Phase III kernel probe on the enlarged environment. Every project constant's transitive foundations must be a subset of `propext`, `Classical.choice`, `Quot.sound`; a project declaration without a proof is rejected. Nested sources, verification probes and copied evidence probes are scanned for proof placeholders and forbidden escapes. No Mathlib or external package is present.

D5b.1's 72 source declaration records, all 78 named/generated types and dependency records, and six generated auxiliary types are compared individually with its frozen evidence. All 466 Phase II named types, 562 additional constant types, 2,114 Phase II dependency records, 738 original signatures and 1,552 original records are also compared individually. Exact old signature output is compared byte-for-byte. The existing archived read-only audit runs separately into fresh D5b.2 evidence and executes all 59 commands; historical writer wrappers are not invoked.

All 871 committed files are checked against hashes and Git blobs before and after verification. Every unchanged pre-existing hash, both D5a documents, historical evidence, branch, HEAD, index and annotated tag objects/targets are rechecked after each audit command. The manifest verifies the two authorised existing-file updates as exact byte transformations. Six consulted reference hashes are checked read-only. New sources and the Phase III verification infrastructure receive addition-equivalent Git whitespace checks without staging.

Exact names, kinds and source lines are in [D5b2_declarations.json](phase3_D5b2_evidence/final/D5b2_declarations.json). [D5b2_theorem_statements.txt](phase3_D5b2_evidence/final/D5b2_theorem_statements.txt) gives the new theorem types; [D5b2_all_constant_statements.txt](phase3_D5b2_evidence/final/D5b2_all_constant_statements.txt) includes generated and definition types. Full combined inventories, preservation results, output hashes and [verification_summary.json](phase3_D5b2_evidence/final/verification_summary.json) are retained alongside them. Exact inventories are reproducible; execution timestamps, timings and build-cache logs describe the particular run.

Final result: **PASS**. All 16 top-level verification commands and the separate archived audit's 59 commands exited 0. The extended aggregate built successfully (45 jobs); the root build succeeded (35 jobs). Individual module compiles produced no warnings or errors.

| Audited item | Verified result |
|---|---|
| New D5b.2 named declarations | 72: 51 theorems, 17 definitions, 3 abbreviations, 1 independent walk inductive |
| New D5b.2 constant types/dependency records | 90: all 72 named declarations and 18 generated constants |
| Full Phase III inventory | 144 names, including 106 theorems; 168 constant types/records |
| Combined project kernel records | 2,282 = 2,114 frozen Phase II + 78 D5b.1 + 90 D5b.2 |
| D5b.1 preserved inventory | All 72 named types, 55 theorem types, 78 dependency/type records and 6 generated types match individually |
| Frozen Phase II | All 466 named types, 562 additional constant types and 2,114 dependency records preserved |
| Original A–C2 | All 738 signatures and 1,552 records preserved; separate archived audit reproduces them byte-identically |
| Physical controls | Seven groups, all `KERNEL_PASS`; no abstract surrogate |
| Existing files | All 871 committed blobs unchanged; 970 of the 972 preflight files byte-identical, with only the two documented authorised transformations |
| Protected references | Six consulted hashes unchanged; both trees accessed read-only |
| Proof scan / assumptions / dependencies | PASS; only the three approved foundations; no external package |
| Git whitespace | PASS for the new mathematical sources, aggregate and verification infrastructure |

The generated constants include the finite-walk constructors, recursors and structural auxiliaries, together with normalization, subtype and quotient-lift proof auxiliaries. All their exact types and transitive dependencies are audited; none is hidden by restricting the inventory to named source theorems.

The unchanged annotated tags and Git index are:

| Tag | Annotated object | Commit target |
|---|---|---|
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |

Index SHA-256: `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4`. The final summary records source and verifier hashes; [preservation_results.json](phase3_D5b2_evidence/final/preservation_results.json) records the exact authorised update rules and successful byte comparisons. Historical reports and evidence, including the earlier authorised Phase II release-report exception, are unchanged.

## 8. Deviations and remaining obligations

No mathematical correction, stronger termination or new assumption was required. Adjacency was made precise as port/mate traversal with two distinct physical darts; its explicit edge-witness equivalence documents the loop convention. The new walk constructors, local-edge entry normalization and quotient maps elaborate the approved specification without changing its carriers or intended physical direction.

H_route/N4 is now proved. The later interaction-block and marked companion claims remain unimplemented. D5b.3 needs its own approval and must construct selected-site incidence on independently defined base native classes, preserve repeated sites/loops, and prove block invariance and a final-orbit surjection without assuming one final orbit per block. Γ/STAR, companion hypergraphs, boxes, LLRR dynamics and scaling work have not begun.

No staging, commit, tag, merge, rebase or push occurs. HEAD and both archival tags remain unchanged. The report, sources and evidence are returned for mathematical review at the D5b.2 boundary.

## 9. Complete new theorem inventory

The appendix below copies the kernel-printed `#check @` type of every new theorem, exposing its full quantified hypotheses and section arguments. A printed `⋯` is Lean's abbreviated display of an existing proof term, not a missing proof or additional premise. Checked probes and source definitions are retained for exact inspection.

### `route_normalize_entry`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:25](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_normalize_entry : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (p : F.Port), TurmiteLean.Phase2.IsEntry F (TurmiteLean.Phase3.routeNormalize U F p)
```

### `route_normalize_mate`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:29](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_normalize_mate : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (p : F.Port),
  TurmiteLean.Phase3.routeNormalize U F ((TurmiteLean.SequentialRepairing.localMatching U F).mate p) =
    TurmiteLean.Phase3.routeNormalize U F p
```

### `route_edge_entry_at_entry`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:46](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_edge_entry_at_entry : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (p : TurmiteLean.Phase2.EntryPort F),
  TurmiteLean.Phase3.routeEdgeEntry U F (TurmiteLean.Phase3.routeEdgeOf U F p.val) = p
```

### `route_edge_entry_edge`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:52](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_edge_entry_edge : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F),
  TurmiteLean.Phase3.routeEdgeOf U F (TurmiteLean.Phase3.routeEdgeEntry U F a).val = a
```

### `route_edge_exit_edge`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:66](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_edge_exit_edge : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F),
  TurmiteLean.Phase3.routeEdgeOf U F (TurmiteLean.Phase3.routeEdgeExit U F a).val = a
```

### `route_edge_darts_distinct`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:70](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_edge_darts_distinct : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F),
  (TurmiteLean.Phase3.routeEdgeExit U F a).val ≠ (TurmiteLean.Phase3.routeEdgeEntry U F a).val
```

### `route_edge_darts_exact`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:74](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_edge_darts_exact : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F) (p : F.Port),
  TurmiteLean.Phase3.routeEdgeOf U F p = a ↔
    p = (TurmiteLean.Phase3.routeEdgeEntry U F a).val ∨ p = (TurmiteLean.Phase3.routeEdgeExit U F a).val
```

### `route_edge_entry_unique`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:85](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_edge_entry_unique : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F) (p : TurmiteLean.Phase2.EntryPort F),
  TurmiteLean.Phase3.routeEdgeOf U F p.val = a → p = TurmiteLean.Phase3.routeEdgeEntry U F a
```

### `route_edge_exit_unique`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:90](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_edge_exit_unique : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.RouteEdge U F) (p : TurmiteLean.Phase2.ExitPort F),
  TurmiteLean.Phase3.routeEdgeOf U F p.val = a → p = TurmiteLean.Phase3.routeEdgeExit U F a
```

### `route_edge_cardinality`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:100](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_edge_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F →
    ∀ (U : TurmiteLean.Configuration), TurmiteLean.HasCardinality (TurmiteLean.Phase3.RouteEdge U F) (2 * F.size)
```

### `route_vertex_cardinality`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:105](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_vertex_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F),
  TurmiteLean.HasCardinality (TurmiteLean.Phase3.RouteVertex T F h) (2 * F.size)
```

### `route_dart_cardinality`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:108](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_dart_cardinality : ∀ (F : TurmiteLean.ExchangedCells),
  TurmiteLean.HasCardinality (TurmiteLean.Phase3.RouteDart F) (4 * F.size)
```

### `route_vertex_endpoints`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:113](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_vertex_endpoints : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.routeVertexOf T F h (TurmiteLean.Phase2.intervalEnd T F h J).val = J ∧
    TurmiteLean.Phase3.routeVertexOf T F h (TurmiteLean.Phase2.intervalStart T F h J).val = J ∧
      (TurmiteLean.Phase2.intervalStart T F h J).val ≠ (TurmiteLean.Phase2.intervalEnd T F h J).val
```

### `route_edge_incidences`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:119](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_edge_incidences : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (a : TurmiteLean.Phase3.RouteEdge U F),
  TurmiteLean.Phase3.RouteIncidence T F h U
      (TurmiteLean.Phase3.routeVertexOf T F h (TurmiteLean.Phase3.routeEdgeEntry U F a).val) a ∧
    TurmiteLean.Phase3.RouteIncidence T F h U
      (TurmiteLean.Phase3.routeVertexOf T F h (TurmiteLean.Phase3.routeEdgeExit U F a).val) a
```

### `route_adjacent_symm`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:129](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_adjacent_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase3.RouteAdjacent T F h U A B → TurmiteLean.Phase3.RouteAdjacent T F h U B A
```

### `route_adjacent_iff_physical_edge`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:134](../TurmiteLean/Phase3/RoutingHypergraph.lean).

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

### `route_connected_refl`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:152](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_connected_refl : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.RouteVertex T F h), TurmiteLean.Phase3.RouteConnected T F h U A A
```

### `route_connected_trans`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:154](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_connected_trans : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B C : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase3.RouteConnected T F h U A B →
    TurmiteLean.Phase3.RouteConnected T F h U B C → TurmiteLean.Phase3.RouteConnected T F h U A C
```

### `route_connected_symm`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:161](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_connected_symm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase3.RouteConnected T F h U A B → TurmiteLean.Phase3.RouteConnected T F h U B A
```

### `route_component_eq_iff`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:176](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_component_eq_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.routeComponent T F h U A = TurmiteLean.Phase3.routeComponent T F h U B ↔
    TurmiteLean.Phase3.RouteConnected T F h U A B
```

### `route_entry_edge_successor`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:181](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_entry_edge_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (p : TurmiteLean.Phase2.EntryPort F),
  TurmiteLean.Phase2.currentSuccessor T F h U (TurmiteLean.Phase3.routeVertexOf T F h p.val) =
    TurmiteLean.Phase3.routeVertexOf T F h ((TurmiteLean.SequentialRepairing.localMatching U F).mate p.val)
```

### `route_physical_edge_native`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:190](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_physical_edge_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (p : TurmiteLean.Phase3.RouteDart F),
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h U (TurmiteLean.Phase3.routeVertexOf T F h p)
    (TurmiteLean.Phase3.routeVertexOf T F h ((TurmiteLean.SequentialRepairing.localMatching U F).mate p))
```

### `route_adjacent_native`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:205](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_adjacent_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase3.RouteAdjacent T F h U A B → TurmiteLean.Phase2.CurrentIntervalOrbit T F h U A B
```

### `route_connected_native`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:210](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_connected_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase3.RouteConnected T F h U A B → TurmiteLean.Phase2.CurrentIntervalOrbit T F h U A B
```

### `route_successor_adjacent`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:218](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_successor_adjacent : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (J : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.RouteAdjacent T F h U J (TurmiteLean.Phase2.currentSuccessor T F h U J)
```

### `route_power_connected`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:222](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_power_connected : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (n : Nat)
  (J : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.RouteConnected T F h U J (TurmiteLean.Phase2.currentIntervalPower T F h U n J)
```

### `route_native_connected`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:228](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_native_connected : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  {A B : TurmiteLean.Phase3.RouteVertex T F h},
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h U A B → TurmiteLean.Phase3.RouteConnected T F h U A B
```

### `route_connected_iff_native`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:236](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_connected_iff_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.RouteConnected T F h U A B ↔ TurmiteLean.Phase2.CurrentIntervalOrbit T F h U A B
```

### `route_to_orbit_class`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:248](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_to_orbit_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (J : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.routeToOrbit T F h U (TurmiteLean.Phase3.routeComponent T F h U J) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J
```

### `orbit_to_route_class`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:251](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.orbit_to_route_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (J : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.orbitToRoute T F h U (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J) =
    TurmiteLean.Phase3.routeComponent T F h U J
```

### `route_orbit_left_inv`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:254](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_orbit_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (C : TurmiteLean.Phase3.RouteComponent T F h U),
  TurmiteLean.Phase3.orbitToRoute T F h U (TurmiteLean.Phase3.routeToOrbit T F h U C) = C
```

### `route_orbit_right_inv`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:259](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_orbit_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (O : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U),
  TurmiteLean.Phase3.routeToOrbit T F h U (TurmiteLean.Phase3.orbitToRoute T F h U O) = O
```

### `route_orbit_representative`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:271](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_orbit_representative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (J : TurmiteLean.Phase3.RouteVertex T F h),
  (TurmiteLean.Phase3.routeOrbitBijection T F h U).toFun (TurmiteLean.Phase3.routeComponent T F h U J) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J
```

### `route_affected_native_class`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:280](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_affected_native_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (agree : TurmiteLean.SequentialRepairing.AgreeOutside T U F) (J : TurmiteLean.Phase3.RouteVertex T F h),
  (TurmiteLean.Phase3.routeAffectedBijection T F h U agree).toFun (TurmiteLean.Phase3.routeComponent T F h U J) =
    (TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection T F h U agree).toFun
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U J)
```

### `route_affected_representative`

Source: [TurmiteLean/Phase3/RoutingHypergraph.lean:284](../TurmiteLean/Phase3/RoutingHypergraph.lean).

```lean
TurmiteLean.Phase3.route_affected_representative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (agree : TurmiteLean.SequentialRepairing.AgreeOutside T U F) (J : TurmiteLean.Phase3.RouteVertex T F h),
  ((TurmiteLean.Phase3.routeAffectedBijection T F h U agree).toFun (TurmiteLean.Phase3.routeComponent T F h U J)).val =
    U.curveComponent (F.global (TurmiteLean.Phase2.intervalEnd T F h J).val)
```

### `RoutingHypergraphExamples.empty_carriers`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:7](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.empty_carriers : ∀ (T U : TurmiteLean.Configuration),
  (∀ (_p : TurmiteLean.Phase3.RouteDart TurmiteLean.GeometricExamples.empty), False) ∧
    (∀ (_a : TurmiteLean.Phase3.RouteEdge U TurmiteLean.GeometricExamples.empty), False) ∧
      (∀ (_J : TurmiteLean.Phase3.RouteVertex T TurmiteLean.GeometricExamples.empty ⋯), False) ∧
        ∀ (_C : TurmiteLean.Phase3.RouteComponent T TurmiteLean.GeometricExamples.empty ⋯ U), False
```

### `RoutingHypergraphExamples.final_skeleton`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:23](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.final_skeleton : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F),
  TurmiteLean.SequentialRepairing.fixedSkeleton T F h (F.switchConfiguration T) =
    TurmiteLean.GeometricSkeleton.graph T F h
```

### `RoutingHypergraphExamples.final_route_classification`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:28](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.final_route_classification : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (A B : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.RouteConnected T F h (F.switchConfiguration T) A B ↔
    (TurmiteLean.GeometricSkeleton.graph T F h).Connected (TurmiteLean.Phase2.intervalEnd T F h A).val
      (TurmiteLean.Phase2.intervalEnd T F h B).val
```

### `RoutingHypergraphExamples.final_route_cardinalities`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:35](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.final_route_cardinalities : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (n : Nat),
  TurmiteLean.HasCardinality (F.AffectedComponents (F.switchConfiguration T)) n →
    TurmiteLean.HasCardinality (TurmiteLean.Phase3.RouteComponent T F h (F.switchConfiguration T)) n ∧
      TurmiteLean.HasCardinality (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) n
```

### `RoutingHypergraphExamples.singleton_join_counts`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:44](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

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

### `RoutingHypergraphExamples.singleton_split_counts`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:49](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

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

### `RoutingHypergraphExamples.singleton_join_connected`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:54](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.singleton_join_connected : ∀ (i j : Fin 2),
  TurmiteLean.Phase3.RouteConnected TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
    (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.blank)
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i)
    (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ j)
```

### `RoutingHypergraphExamples.singleton_split_connected_iff`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:60](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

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

### `RoutingHypergraphExamples.physical_loop`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:70](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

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

### `RoutingHypergraphExamples.physical_parallel_edges`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:83](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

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

### `RoutingHypergraphExamples.parallel_edge_count`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:103](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.parallel_edge_count : TurmiteLean.HasCardinality
  (TurmiteLean.Phase3.RouteEdge
    (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.blank)
    TurmiteLean.GeometricExamples.single)
  2
```

### `RoutingHypergraphExamples.adjacent_empty_routing`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:107](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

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

### `RoutingHypergraphExamples.separated_connected_iff`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:132](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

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

### `RoutingHypergraphExamples.separated_distinct_components`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:139](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

```lean
TurmiteLean.Phase3.RoutingHypergraphExamples.separated_distinct_components : TurmiteLean.Phase3.routeComponent
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
    (TurmiteLean.GeometricExamples.separated.switchConfiguration TurmiteLean.GeometricExamples.blank)
    (TurmiteLean.Phase3.RoutingHypergraphExamples.separatedInterval 0) ≠
  TurmiteLean.Phase3.routeComponent TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯
    (TurmiteLean.GeometricExamples.separated.switchConfiguration TurmiteLean.GeometricExamples.blank)
    (TurmiteLean.Phase3.RoutingHypergraphExamples.separatedInterval 1)
```

### `RoutingHypergraphExamples.separated_counts`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:150](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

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

### `RoutingHypergraphExamples.shared_cell_negative`

Source: [TurmiteLean/Phase3/RoutingHypergraphExamples.lean:156](../TurmiteLean/Phase3/RoutingHypergraphExamples.lean).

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
