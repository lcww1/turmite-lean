# Milestone A — formal verification report

Date: 2026-10-11. **A1–A5 complete; all delivered proofs accepted by Lean.**

This is the historical Milestone A report. B1 was subsequently completed in
[milestone_B1_report.md](milestone_B1_report.md). The shared verification evidence
files now include both milestones; the 126-declaration count below records the
original A audit.

B2 reconstruction is subsequently recorded in [milestone_B2_report.md](milestone_B2_report.md).

C1 cell-coordinate box reconstruction is subsequently recorded in [milestone_C1_report.md](milestone_C1_report.md); this report retains its historical verification counts.

## Toolchain, dependencies and files

Lean 4.34.1, arm64-apple-darwin24.6.0, commit
`5045d0056413266e57c625dcd7c365b10e377c52` as reported by the installed toolchain
(the exact runtime version is also recorded in `verification_log.txt`). Lake
5.0.0-src+5045d00. No external packages or Mathlib were added. All modules import
only Lean/Std or other modules in this library.

Created:

* `TurmiteLean/Matching.lean`: finiteness, cell-side half-edge labels, perfect matchings and undirected matching edges.
* `TurmiteLean/AlternatingGraph.lean`: tagged edges, incidence, connectivity, component quotient and generator words.
* `TurmiteLean/OrbitCorrespondence.lean`: product permutation, orbit quotient, two-orbit theorem, exchange and unordered-pair bijection.
* `TurmiteLean/FiniteCycles.lean`: finite repetition, minimal periods and explicit alternating-cycle coordinates.
* `TurmiteLean/Examples.lean`: exact partitions, orbit periods, finite counts and degenerate/disconnected tests.
* `docs/mathematical_specification.md`: sources, corrected conventions, proof statements fixed before implementation and scope distinctions.
* `docs/theorem_statements.txt`, `docs/kernel_axiom_audit.txt`, `docs/verification_log.txt`: generated verification evidence.
* `scripts/KernelAudit.lean`, `scripts/TheoremStatements.lean`, `scripts/verify.sh`: reproducible verification and statement/dependency inspection.

Modified `TurmiteLean.lean` to import all milestone modules, and `README.md` to describe the result and verification. The pre-existing `Basic.lean` scaffold is preserved and compiled separately. `AGENTS.md`, Lake configuration, toolchain file and dependency manifest are unchanged. All project writes were within `turmite-lean/`; temporary diagnostic captures in the authorised temporary area were removed. Neither reference tree nor its Git metadata, manuscripts, simulation code, caches or outputs was altered.

## Definitions and assumptions

`FinitePorts P := ∃ ports : List P, ∀ p, p ∈ ports`. This is ordinary finite enumeration; repetitions in the witness list are harmless. `HalfEdge Cell` stores a cell and one of four `Side` values. Here Cell is the exchanged-cell type. `finite_halfEdges` proves that finite cells give finite half-edge ports. No two labels are identified merely because they share a geometric midpoint.

`PerfectMatching P` has only `mate : P → P`, `involutive : ∀ p, mate (mate p) = p`, and `fixedPointFree : ∀ p, mate p ≠ p`. `AlternatingGraph P` contains two such matchings, `segment` (S) and `repairing` (R). Undirected matching edges are quotient classes identifying just the two matched endpoints. The graph's edge type is a dependent pair of an S/R tag and an undirected matching edge.

`Connected p q` is finite reachability by matching edges. `Component` is its quotient. `Q p = S(R(p))`, `Qinv p = R(S(p))`, and `power n p = Qⁿ(p)`. `Orbit p q := ∃ m n, power m p = power n q`; `OrbitClass` is its quotient. Forward/backward reachability equivalence and finite forward reachability equivalence are proved.

The universal correspondence needs **only the two involutions and their absence of fixed points**, and actually holds on arbitrary carriers. Finite closure additionally assumes `FinitePorts P`. A chosen port p identifies a nonempty component; no global nonemptiness, planarity, orientation, geometric positions, tiling, old pairing, or origin marker is assumed. The empty carrier is allowed and has no port-indexed component theorem to instantiate.

The manuscript supplies that extracted S and R satisfy these matching hypotheses. Lean does not yet derive that fact from a tiling. The desired orbit correspondence, bipartition and cycle structure are never assumptions.

## Exact principal statements and proof correspondence

Below G is an `AlternatingGraph P`, S = `G.segment.mate`, R = `G.repairing.mate`. Names without another prefix are in `TurmiteLean.AlternatingGraph`. Complete signatures, including every implicit parameter and supporting theorem, are in [theorem_statements.txt](theorem_statements.txt), produced by Lean's `#check @...`.

### A1 — perfect matching

In namespace `TurmiteLean.PerfectMatching`, with M : `PerfectMatching P`:

```lean
injective {p q : P} (h : M.mate p = M.mate q) : p = q
surjective (p : P) : ∃ q, M.mate q = p
matching_symmetry (p q : P) : M.mate p = q ↔ M.mate q = p
bijection : Bijection P P
edge_eq_iff (p q : P) : M.edge p = M.edge q ↔ p = q ∨ M.mate p = q
```

These prove the involution/perfect-matching interpretation of §12gj v2 §0. Finiteness is separate, so these proofs apply more generally.

### A2 — multiplicity and components

```lean
incidenceBijection (p : P) : Bijection EdgeTag (G.Incidence p)
parallel_edges_distinct (p : P) :
  G.edgeAt p .segment ≠ G.edgeAt p .repairing
incident_endpoints (p q : P) (tag : EdgeTag) :
  G.Incident p (G.edgeAt q tag) ↔
    p = q ∨ (G.matching tag).mate p = q
component_eq_iff (p q : P) : G.component p = G.component q ↔ G.Connected p q
connected_iff_word (p q : P) : G.Connected p q ↔ ∃ w, G.follow w p = q
```

`EdgeTag` has exactly two constructors. The incidence bijection proves degree two **counting edges**, even when S(p) = R(p). Generator words are established as equivalent to actual edge paths; this is not an alternative connectivity assumption. These are the abstract graph assertions of §12gj S1.

### A3 — finite alternating cycles

```lean
exists_positive_period (finite : FinitePorts P) (p : P) :
  ∃ n, 0 < n ∧ G.power n p = p
component_alternating_cycle (finite : FinitePorts P) (p : P) :
  Nonempty (G.AlternatingCycle p)
```

`AlternatingCycle p` contains a positive length ℓ, vertices `u : Fin ℓ → P`, base u₀ = p, injectivity of u, disjointness of uᵢ from every S(uⱼ),

```text
Q(uᵢ) = u_{(i+1) mod ℓ}
R(uᵢ) = S(u_{(i+1) mod ℓ})
Connected(p,q) iff ∃ i, q = uᵢ or q = S(uᵢ).
```

In namespace `TurmiteLean.AlternatingGraph.AlternatingCycle`:

```lean
componentBijection (cycle : G.AlternatingCycle p) :
  Bijection (Fin cycle.length × Bool) {q : P // G.Connected p q}
```

Thus all 2ℓ vertices occur exactly once, and the matching equations give the alternating cycle with its tagged edges. The case ℓ = 1 is two vertices with two parallel edges. This proves the finite alternating-cycle part of §12gj S1; finite repetition is proved by an exhaustive-list pigeonhole argument, not assumed.

### A4 — two orbits and unordered pairs

```lean
productPermutation : Bijection P P
orbit_iff_forward_or_backward (p q : P) :
  G.Orbit p q ↔ (∃ n, G.power n p = q) ∨ (∃ n, G.power n q = p)
orbit_iff_forward (finite : FinitePorts P) (p q : P) :
  G.Orbit p q ↔ ∃ n, G.power n p = q
not_orbit_segment (p : P) : ¬ G.Orbit p (S p)
orbit_segment {p q : P} (h : G.Orbit p q) : G.Orbit (S p) (S q)
repairing_same_exchanged_orbit (p : P) : G.Orbit (S p) (R p)
connected_iff_two_orbits (p q : P) :
  G.Connected p q ↔ G.Orbit p q ∨ G.Orbit (S p) q
exchangeOrbit_involutive (o : G.OrbitClass) :
  G.exchangeOrbit (G.exchangeOrbit o) = o
exchangeOrbit_fixedPointFree (o : G.OrbitClass) : G.exchangeOrbit o ≠ o
exchangedOrbitBijection (p : P) :
  Bijection {q : P // G.Orbit p q} {q : P // G.Orbit (S p) q}
```

The exact class-level assertion is:

```lean
component_exactly_two_orbits (p : P) :
  G.orbitClass p ≠ G.orbitClass (S p) ∧
  ∀ o : G.OrbitClass, G.orbitComponent o = G.component p ↔
    o = G.orbitClass p ∨ o = G.orbitClass (S p)
componentOrbitFiberBijection (p : P) :
  Bijection Bool {o : G.OrbitClass // G.orbitComponent o = G.component p}
componentOrbitPairBijection : Bijection G.Component G.OrbitPair
orbitPair_members (o t : G.OrbitClass) :
  G.PairContains (G.orbitPair o) t ↔ t = o ∨ t = G.exchangeOrbit o
```

**Principal result:** `TurmiteLean.AlternatingGraph.componentOrbitPairBijection`, together with `component_exactly_two_orbits` and `orbitPair_members`. `OrbitPair` is an unordered edge of the proved fixed-point-free involution on orbit classes. Its literal membership is exactly {O,S(O)}; every pair has two distinct members (`orbitPair_exactly_two`). Both inverse laws of the bijection are kernel-checked.

For distinctness, `power_ne_segment` reduces an alleged equation Qⁿ(p) = S(p) by two steps, changing basepoint to Q(p). The base cases contradict fixed-point-freeness of S or R. Common forward iterates reduce to forward or backward powers by cancellation. Normal forms for connected paths then give exactly the two disjoint orbits.

These prove §12gl review item 6 and §12gm P1(i)'s combinatorial claim, including its two-cycle example. For finite class sets, the two-element fibers give c(Q) = 2c(S ∪ R), or c(S ∪ R) = c(Q)/2. This project expresses the general result as bijections and exact fibers, rather than introducing a separate numerical cardinality API.

`shared_edge_two_singletons` additionally proves: if S(p) = R(p), both p and S(p) are fixed by Q, `Connected p q ↔ q = p ∨ q = S(p)`, and `Orbit p q ↔ q = p`.

### A5 — kernel-checked finite examples

| Example | S | R | Components | Q-orbits |
|---|---|---|---|---|
| `shared` on Fin 2 | (0 1) | (0 1) | {0,1} | {0}, {1} |
| `four` on Fin 4 | (0 1)(2 3) | (0 3)(1 2) | {0,1,2,3} | {0,2}, {1,3} |
| `six` on Fin 6 | (0 1)(2 3)(4 5) | (0 5)(1 2)(3 4) | {0,1,2,3,4,5} | {0,4,2}, {1,3,5} |
| `disconnected` on Fin 6 | (0 1)(2 3)(4 5) | (0 1)(2 5)(3 4) | {0,1}, {2,3,4,5} | {0}, {1}, {2,4}, {3,5} |

In namespace `TurmiteLean.Examples`:

* `shared_edge_test` proves distinct parallel edges, universal connectivity and `Orbit p q ↔ p = q`.
* `four_orbit_partition` and `six_orbit_partition` prove `Orbit p q ↔ p.val % 2 = q.val % 2`.
* `four_cycle_test` proves universal connectivity, Q²(p) = p with Q(p) ≠ p, and distinct orbit classes of 0 and 1.
* `six_cycle_test` proves universal connectivity, Q³(p) = p with Q(p) ≠ p and Q²(p) ≠ p, and distinct orbit classes of 0 and 1.
* `disconnected_orbit_partition` and `disconnected_component_partition` prove exact equality-of-label characterisations. `disconnected_test` proves 0 and 2 disconnected, 2 and 5 connected, the component of 0 exactly {0,1}, and the component of 2 exactly the ports with value ≥ 2.
* `{shared,four,six}ComponentBijection : Bijection ...Component (Fin 1)` and the corresponding `OrbitBijection : Bijection ...OrbitClass (Fin 2)` prove exact counts. `disconnectedComponentBijection` and `disconnectedOrbitBijection` give Fin 2 and Fin 4 respectively.
* `finite_cycle_examples` applies the full finite-cycle theorem to all four examples.

Matching hypotheses and finite classifications are checked by trusted `decide`. Infinite-looking orbit and connected predicates are reduced using the proved general theorems; they are not merely evaluated or instantiated without checking the asserted partitions.

## Verification evidence

After each substantial module, direct compilation and `lake build` were run. Final verification is reproducible with `sh scripts/verify.sh`, and recorded in [verification_log.txt](verification_log.txt). The final `lake build` succeeds. Every delivered module, the library root, the preserved Basic scaffold and the two inspection scripts compile successfully.

The source scan finds no proof placeholders, unproved project axioms, native evaluation tactics, unsafe declarations or implementation overrides. The transitive kernel audit of all 126 exported definitions/theorems reports **only Lean's standard foundations**: `propext`, `Quot.sound`, and, where classical finite/choice arguments are used, `Classical.choice`. In particular the principal unordered-pair bijection depends only on `propext` and `Quot.sound`. These are Lean's built-in foundations, not assumptions about the desired theorem; no custom axioms or `sorryAx` occur. See [kernel_axiom_audit.txt](kernel_axiom_audit.txt).

## Discrepancies and remaining scope

The mathematical specification records the source discrepancies explicitly: the blind derivation's earlier midpoint convention and Z term, §12gj's still-version-1 heading despite the corrected v2 body, the mixed geometric wording `P ∪ internal midpoints` in S1, the inclusion/exclusion convention for Born, and the M = 0 origin exception. They do not create an unresolved ambiguity in the abstract **port-level** matching problem. No additional hypotheses were needed to rescue the proposed Milestone A statements; no statement was weakened to secure compilation.

**Formally proved:** A1–A5, including finite alternating cycles, two distinct product-permutation orbits per component, exchange by S, exact unordered-pair bijection, and the required examples.

**Not yet formalised:** extraction of S from actual old tiling curves, inclusion and geometry of empty segments as tiling objects, the local tile table producing R, |P| = 4M as a numeric cardinal theorem, correspondence with actual new tiling components/Born°/Γ, boxes and diameter bins, reconstruction of lost components, planarity, containment S5′, joins/splits, or population identities. `HalfEdge` provides the correct labels and finite enumeration; the generic core does not claim to certify their extraction from the manuscript's dynamics. All these boundaries are documented rather than assumed.

## Recommendations for Milestone B

Only after separate authorisation, specialise the core to exchanged cell-side labels, formalise the tile pairings and segment extraction (including empty intervals), and prove that traversing the tagged graph reconstructs the new tiling curves. Address the manuscript's mixed graph wording explicitly when giving the geometric model. Box decorations can then be added with an explicit empty-box value and the necessary F-cell contribution. Keep the origin/M = 0 branch separate. Statistical scaling laws require further mathematics and are not consequences of A.

No Milestone B or C work has begun.
