# Phase II D2 — Interval-orbit reconstruction

2026-10-12. **D2 completed and kernel verified.** D3–D5 have not begun. This report concerns the native interval permutation approved in D1 and its relationship to the independently defined affected new curves.

For every configuration T, finite duplicate-free exchanged-cell set F, and
`h : SegmentExtraction.Terminates T F`, the accepted declaration
`TurmiteLean.Phase2.intervalOrbitReconstructionBijection` proves

$$\boxed{\operatorname{IntervalOrbitClass}(T,F,h)
\cong F.\operatorname{AffectedComponents}(F.\operatorname{switchConfiguration}(T)).}$$

An affected reconstructed curve corresponds to one native interval orbit and two distinct full-Q orbits. The factor of two is proved as an explicit two-element fibre, including parallel S/R edges.

## Delivered files and scope

- [OrbitReconstruction.lean](../TurmiteLean/Phase2/OrbitReconstruction.lean) proves colouring preservation, the orbit/connectivity equivalences, quotient maps, inverse identities, geometric reconstruction and full-Q orbit-pair/fibre comparisons.
- [OrbitReconstructionExamples.lean](../TurmiteLean/Phase2/OrbitReconstructionExamples.lean) transfers the six archived component classifications to native interval-orbit counts and verifies the requested geometric edge cases.
- [All.lean](../TurmiteLean/Phase2/All.lean) adds the two D2 imports. The archived root import is unchanged.
- [verify_phase2.sh](../scripts/verify_phase2.sh) and [verify_phase2.py](../scripts/verify_phase2.py) write new evidence to [phase2_D2_evidence](phase2_D2_evidence/verification_summary.json) and check the approved D1 entries individually. The existing [KernelAudit.lean](../scripts/phase2/KernelAudit.lean) is unchanged.

All mathematical declarations are in `TurmiteLean.Phase2`, with examples in `TurmiteLean.Phase2.OrbitExamples`. D1's entry carriers, canonical normalization, interval permutation, directional conjugacies, powers and native orbit relation are reused byte-for-byte. No new geometric extraction or curve-connectivity definition is introduced.

The hypotheses are exactly T, F and h. F already contains its finite cell list and duplicate-freeness proof. There is no positivity, global curve finiteness, finite rotor support, planar topology, origin, Born°, Γ/companion or LLRR dynamics hypothesis. Numerical examples use the archived geometric configurations and termination witnesses.

## Entry-orbit connectivity

Write `G = GeometricSkeleton.graph T F h`, `S = G.segment`, `R = G.repairing`, and `Q = S ∘ R`. The entry flag is the unchanged D1 `entryFlag F p`, namely `TruchetOrientation.isEntry (F.global p)`.

The accepted entry-port statement is

$$G.\operatorname{Orbit}(p.val,q.val)
\iff G.\operatorname{Connected}(p.val,q.val),\qquad p,q:\operatorname{EntryPort}(F).$$

Its proof follows the required archived normal form:

1. D1's `segment_flip` and `repairing_flip` imply `χ(Q(p)) = χ(p)`. This is `product_entryFlag`.
2. Induction proves `χ(Q^n(p)) = χ(p)` in `power_entryFlag`.
3. The common-forward-iterate definition of full-Q `Orbit` then implies equality of endpoint flags, proved in `port_orbit_preserves_entryFlag`.
4. For entries p and q, S(p) has flag false and q has flag true. Thus `no_exit_entry_orbit` rules out `G.Orbit (S(p)) q`.
5. `entry_orbit_iff_connected` reuses `AlternatingGraph.connected_iff_two_orbits` and eliminates precisely that second alternative. The forward implication uses the archived `orbit_connected`.

This argument does not assume an orbit representative is an entry. The subtype parameters supply the entry proofs at exactly the point where the second alternative is excluded. Empty carriers need no separate positivity assumption.

## Native interval-orbit equivalences

The preserved D1 relation is

$$\operatorname{IntervalOrbit}(I,J)
\iff\exists m,n\in\mathbb N:\widehat Q^m(I)=\widehat Q^n(J).$$

It still mentions neither skeleton connectivity nor reconstructed curves. D2 proves

$$\operatorname{IntervalOrbit}(I,J)
\iff G.\operatorname{Orbit}(e(I).val,e(J).val)
\iff G.\operatorname{Connected}(e(I).val,e(J).val).$$

`interval_orbit_iff_port_orbit` applies D1's `interval_power_end` to a native common-iterate equality for the forward implication. For the reverse implication it uses the archived `orbit_iff_forward_or_backward` to obtain either `Q^n(e(I)) = e(J)` or `Q^n(e(J)) = e(I)`. Conjugacy and injectivity of the canonical entry-end bijection give interval witnesses `(n,0)` or `(0,n)` respectively.

The archived forward/backward theorem itself follows from power injectivity and does not need a separately assumed finite period. Consequently this step introduces no new finiteness premise. The independently named central theorem is `interval_orbit_iff_connected`.

## Quotient bijection and inverse

The forward map is the quotient lift

$$\Phi([I])=G.\operatorname{component}(e(I).val).$$

`intervalOrbitComponent` is well-defined by the central equivalence and the archived `component_eq_iff`. `intervalOrbitComponent_class` records its representative formula.

The inverse is also a quotient lift:

$$G.\operatorname{component}(p)\longmapsto
\bigl[\operatorname{edge}_S(n(p))\bigr],$$

where D1's n fixes entries and applies S to exits. `normalize_component` proves explicitly

$$G.\operatorname{component}(n(p))=G.\operatorname{component}(p).$$

If p is an exit, normalization crosses its actual segment edge, preserving the component. This equality and the central equivalence prove that `componentIntervalOrbit` is independent of the representative port. No representative-selection function or component orientation choice is needed in either new quotient map.

`interval_orbit_component_left_inv` uses normalization of an already-entry endpoint and D1's `j(e(I))=I`. `interval_orbit_component_right_inv` uses `e(j(n(p)))=n(p)` and `normalize_component`. Their proof fields form `intervalOrbitComponentBijection` for all T,F,h, including F empty.

## Geometric reconstruction and representatives

The principal definition is exactly the requested composition:

```lean
noncomputable def intervalOrbitReconstructionBijection :
    Bijection (IntervalOrbitClass T F h) (F.AffectedComponents (F.switchConfiguration T)) :=
  (intervalOrbitComponentBijection T F h).trans (Reconstruction.reconstructionBijection T F h)
```

The accepted `interval_reconstruction_class` gives

$$\operatorname{reconstruct}([I])=
\operatorname{Reconstruction.newComponent}(T,F,e(I).val).$$

The identity is definitional through the forward quotient lifts and archived reconstruction map. Thus it identifies the actual affected curve through the labelled entry endpoint, rather than only comparing cardinalities. Any classical choice in the affected-curve inverse belongs to the already verified B2 bijection; the new component inverse uses invariant normalization.

`interval_reconstruction_eq_iff` proves

$$\operatorname{reconstruct}([I])=\operatorname{reconstruct}([J])
\iff\operatorname{IntervalOrbit}(I,J).$$

It uses the representative identity, archived `Reconstruction.newComponent_eq_iff`, and the central native-orbit/connectivity equivalence. Curve classes on the target remain the independently defined classes meeting F.

## Orbit pairs and the factor of two

`intervalOrbitPairBijection` composes the new component bijection with the archived `componentOrbitPairBijection`, using the existing `G.OrbitPair` matching-edge quotient. It creates no new unordered-pair representation.

`interval_orbit_pair_class` and `interval_orbit_pair_members` establish the exact pair

$$[I]\longmapsto
\{G.\operatorname{orbitClass}(e(I).val),
G.\operatorname{orbitClass}(S(e(I).val))\}.$$

The two classes are distinct by `interval_orbit_full_orbits_distinct`.

For each interval I, `intervalOrbitFiberBijection` reuses the archived `componentOrbitFiberBijection` to provide

$$\operatorname{Bool}\cong
\{o:G.\operatorname{OrbitClass}\mid
G.\operatorname{orbitComponent}(o)=\Phi([I])\}.$$

`interval_orbit_fiber_entry` maps false to the entry full-Q class; `interval_orbit_fiber_exit` maps true to its S-exchanged exit class. These are explicit identities. `interval_orbit_two_full_orbit_fiber` extends existence of this bijection to every native orbit class O by quotient induction; `interval_orbit_fiber_cardinality` certifies its fibre cardinality as 2. No nonempty-carrier or unproved finite-cardinality hypothesis is introduced.

The factor of two is formalised by these fibre results. A separate global numerical cardinality formula was optional and is not added. The fibres already state the exact structural correspondence, including the empty orbit carrier and the degenerate parallel-edge component.

## Geometric examples

Counts below are obtained by composing `intervalOrbitComponentBijection` with the archived component bijections. The empty case uses `ReconstructionExamples.empty_component_counts`. The helper `OrbitExamples.interval_orbit_count` transports an actual supplied classification bijection; it does not define a count from the expected numeral.

| Archived configuration | Termination witness | Native interval-orbit count | Archived classification |
|---|---|---:|---|
| `empty`, arbitrary T | `empty_terminates T` | 0 | `empty_component_counts T` |
| `single`, `blank` | `blank_terminates single` | 1 | `singleComponentBijection` |
| `adjacent`, `blank` | `blank_terminates adjacent` | 1 | `adjacentComponentBijection` |
| `separated`, `blank` | `blank_terminates separated` | 2 | `separatedComponentBijection` |
| `clusters`, `blank` | `blank_terminates clusters` | 3 | `clusterComponentBijection` |
| `single`, `sharedOld` | `shared_terminates` | 2 | `sharedComponentBijection` |

Additional accepted checks use these same physical configurations:

- `shared_interval_fixed` proves every parallel S/R segment in the shared-edge singleton configuration is fixed by the interval successor.
- `shared_native_orbit_singleton` proves its native orbit contains precisely that interval label. `shared_two_distinct_singleton_full_orbits` proves its two full-Q classes are distinct and each port-orbit relation is a singleton.
- `adjacent_empty_segment_in_orbit` combines the archived first return of length zero from `adjacentEast` to `adjacentWest` with membership in the native orbit of every interval in the adjacent example. It retains the empty segment label. D1's distinct endpoint and endpoint-normalization results remain available unchanged.
- `shared_cell_distinct_interval_orbits` proves equal physical cell coordinates, unequal native orbit classes, and unequal reconstructed affected curves for the north/south entry-labelled intervals. It reuses the archived `shared_curves_distinct` result.
- `empty_no_orbits_or_affected_curves` eliminates both carriers for the empty exchange set, for arbitrary T.

Every requested example is established from archived geometry. No abstract matching example replaces a geometric check, and no missing geometric lemma or stronger hypothesis was needed.

## Exact declaration names and hypotheses

The [D2 theorem statements](phase2_D2_evidence/d2_theorem_statements.txt) contain all 33 named theorem signatures from Lean. The [D2 declaration statements](phase2_D2_evidence/d2_declaration_statements.txt) also include the six new definitions. The [constant signatures](phase2_D2_evidence/d2_all_constant_statements.txt) include all 42 additional kernel constants, including generated helpers. These are the precise accepted types; Lean's printer elides some proof terms in the concrete termination witnesses, whose names are stated above and in the source.

In the following table, `H` abbreviates the exact parameters `(T : Configuration)`, `(F : ExchangedCells)`, `(h : SegmentExtraction.Terminates T F)`. All names in the first table have prefix `TurmiteLean.Phase2.`. E means `EntryPort F`, 𝓘 means `Interval T F h`, 𝒪 means `IntervalOrbitClass T F h`, and G is the actual geometric skeleton. Variables listed after H are additional parameters, not extra assumptions.

| Declaration | Exact parameters or premises after H | Accepted conclusion / purpose |
|---|---|---|
| `product_entryFlag` | `p : F.Port` | Q preserves the flag |
| `power_entryFlag` | `n : Nat`, `p : F.Port` | Every Q power preserves the flag |
| `port_orbit_preserves_entryFlag` | implicit `p q : F.Port`, `orbit : G.Orbit p q` | Flags agree |
| `no_exit_entry_orbit` | `p q : E` | `¬ G.Orbit (S.mate p.val) q.val` |
| `entry_orbit_iff_connected` | `p q : E` | Full-Q orbit iff skeleton connectivity |
| `interval_orbit_iff_port_orbit` | `I J : 𝓘` | Native orbit iff full-Q orbit of entry ends |
| `interval_orbit_iff_connected` | `I J : 𝓘` | Native orbit iff skeleton connectivity of entry ends |
| `normalize_component` | `p : F.Port` | Normalization preserves component |
| `intervalOrbitComponent` (definition) | none | Native orbit quotient → skeleton component quotient |
| `intervalOrbitComponent_class` | `I : 𝓘` | Forward representative formula |
| `componentIntervalOrbit` (definition) | none | Inverse component quotient lift |
| `interval_orbit_component_left_inv` | `O : 𝒪` | Inverse after forward equals O |
| `interval_orbit_component_right_inv` | `C : G.Component` | Forward after inverse equals C |
| `intervalOrbitComponentBijection` (definition) | none | Proof-bearing component bijection |
| `intervalOrbitReconstructionBijection` (definition) | none | Proof-bearing affected-curve bijection |
| `interval_reconstruction_class` | `I : 𝓘` | Image is archived `newComponent` at its entry end |
| `interval_reconstruction_eq_iff` | `I J : 𝓘` | Same reconstructed curve iff native orbit |
| `intervalOrbitPairBijection` (definition) | none | Native orbits ↔ existing full-Q orbit pairs |
| `interval_orbit_pair_class` | `I : 𝓘` | Representative orbit-pair formula |
| `interval_orbit_pair_members` | `I : 𝓘`, `o : G.OrbitClass` | Pair membership iff entry class or its S-exchange |
| `intervalOrbitFiberBijection` (definition) | `I : 𝓘` | Bool ↔ full-Q orbit fibre over `[I]` |
| `interval_orbit_fiber_entry` | `I : 𝓘` | False image is entry orbit |
| `interval_orbit_fiber_exit` | `I : 𝓘` | True image is S-exchanged exit orbit |
| `interval_orbit_two_full_orbit_fiber` | `O : 𝒪` | Nonempty proof-bearing Bool/fibre bijection for every O |
| `interval_orbit_full_orbits_distinct` | `I : 𝓘` | Entry and exit full-Q classes differ |
| `interval_orbit_fiber_cardinality` | `O : 𝒪` | Fibre has cardinality 2 |

The following names have prefix `TurmiteLean.Phase2.OrbitExamples.`. Fixed configurations and witnesses are as in the six-count table; there are no omitted geometric or dynamical premises.

| Theorem | Exact parameters or premises | Accepted conclusion |
|---|---|---|
| `interval_orbit_count` | implicit `n : Nat`, H, `e : Bijection G.Component (Fin n)` | Native quotient has cardinality n |
| `empty_interval_orbit_count` | `T : Configuration` | Empty example count 0 |
| `single_interval_orbit_count` | none | Single/blank count 1 |
| `adjacent_interval_orbit_count` | none | Adjacent/blank count 1 |
| `separated_interval_orbit_count` | none | Separated/blank count 2 |
| `cluster_interval_orbit_count` | none | Clusters/blank count 3 |
| `shared_interval_orbit_count` | none | Shared-edge singleton count 2 |
| `empty_no_orbits_or_affected_curves` | `T : Configuration` | Both empty carriers admit no element |
| `shared_interval_fixed` | `p : single.Port` | Its S-edge is fixed under the shared configuration's successor |
| `shared_native_orbit_singleton` | `p : single.Port`, `J : Interval sharedOld single shared_terminates` | Orbit of `S.edge p` contains J iff `J = S.edge p` |
| `shared_two_distinct_singleton_full_orbits` | `p : single.Port` | Distinct full classes at p/S(p), each singleton |
| `adjacent_empty_segment_in_orbit` | `J : Interval blank adjacent (blank_terminates adjacent)` | First return length 0 and empty label in J's native orbit |
| `shared_cell_distinct_interval_orbits` | none | Same cell, distinct native classes and affected curves |

## Verification evidence

Initial integrity and verification passed before new mathematical source was created. [initial_integrity_check.json](phase2_D2_evidence/initial_integrity_check.json) records the initial D1 source and infrastructure hashes. The initial D1-only build, kernel audit, archived build and archived verifier outputs are retained under [initial](phase2_D2_evidence/initial/verification_summary.json).

The final [verification_summary.json](phase2_D2_evidence/verification_summary.json) records every command, exit code, timestamp, duration and output hash. Both verification runs used the pinned Lean 4.34.1 toolchain. Final results:

| Check / inventory | Result |
|---|---|
| `lake build TurmiteLean.Phase2.All` | PASS, 39 jobs |
| Independent compilation of all five nested Phase II source files | PASS |
| Archived `lake build` | PASS, 35 jobs |
| Separate `sh scripts/verify.sh` | PASS, original counts unchanged |
| `sh scripts/verify_phase2.sh` | PASS |
| D2 named declarations | 39: 33 theorems and six definitions |
| Combined D1+D2 named declarations | 144: 100 theorems and 44 definitions/abbreviations |
| Additional kernel records materialised during D2 | 42 |
| Combined Phase II additions beyond A–C2 | 174 |
| Combined A–C2 + Phase II kernel records | 1,726 |
| Original archived named signatures / kernel records | All 738 / 1,552 entries preserved individually |
| Approved D1 named signatures / additional kernel records | All 105 / 132 entries preserved individually |
| Nested source, infrastructure and generated-probe scan | PASS, nine Lean files |
| Custom foundations or proof placeholders | None; only `propext`, `Classical.choice`, `Quot.sound` |

The 42 additional records comprise 39 explicitly named source declarations, two generated quotient-lift proof helpers (`componentIntervalOrbit._proof_1` and `intervalOrbitComponent._proof_1`), and one newly materialised equation for the unchanged D1 definition (`normalizedEntry.eq_1`). The latter is an additional accepted constant, not a changed D1 entry. The two previously materialised `Tile.switch` equations remain part of the preserved D1 inventory.

The audit enumerates every `TurmiteLean` constant in the aggregate environment and collects its transitive dependencies, then checks exact signatures for every Phase II/additional constant, including generated helpers. Counts of named theorems are kept separate from declaration counts and kernel-constant counts. Canonical signature/dependency inventories are deterministic; command timings and cached-build logs naturally describe this execution.

Evidence includes [combined declarations](phase2_D2_evidence/phase2_declarations.json), [combined kernel audit](phase2_D2_evidence/combined_kernel_axiom_audit.txt), [D2 kernel additions](phase2_D2_evidence/d2_kernel_axiom_audit.txt), [verified source hashes](phase2_D2_evidence/verified_source_sha256.json), [preservation manifest](phase2_D2_evidence/preservation_manifest.json), [baseline preservation results](phase2_D2_evidence/baseline_preservation_results.json), [build log](phase2_D2_evidence/phase2_build.txt) and [archived verification log](phase2_D2_evidence/archived_verify.txt).

## Preservation and working arrangement

HEAD remains `c47a5eae91281790758b73ae1269d6a3f1386300` on `phase2-interval-permutation`. The annotated tag `truchet-lean-v1.0-A-C2` retains object `42d2726b4febe495af69462284d8ece9ef070c57` and still resolves to that archived commit.

All 106 archived files match both their recorded SHA-256 hashes and committed Git blobs byte-for-byte. Both approved D0 documents, the approved D1 report, both D1 mathematical sources and all 20 D1 evidence files are unchanged. The original verifier and frozen C2 inventories are unchanged; the separate archived verification reproduces the original signature/dependency outputs exactly.

Initial and final D1 mathematical source hashes are identical:

| Source | SHA-256 |
|---|---|
| `TurmiteLean/Phase2/EntryPorts.lean` | `9c95e09f1b52746143833d8a59c40a9c67e8068b8cb416cbfc73a340567ec2d8` |
| `TurmiteLean/Phase2/SegmentPermutation.lean` | `e51d748e26efc21a6b2c7283a63695dc6f598799ef4c0a2d3b8a5fbdf5617256` |

Only the authorised aggregate import and Phase II Python/shell verifier were extended. Their approved D1 hashes remain recorded unchanged in D1 evidence and in the new initial preservation record; their current hashes are recorded separately in D2 evidence. Routing new output to D2 was necessary before the initial Phase II rerun to preserve the historical D1 logs. No historical record was rewritten.

Neither protected reference directory was altered or used as a command working directory. No commit, tag, merge, rebase or push was performed. The index and tracked-file diff remain empty; D0–D2 files remain intentionally unstaged/untracked. The [final integrity check](phase2_D2_evidence/final_integrity_check.json) records the final Git and preservation checks.

## Discrepancies and remaining D3 obligations

No mathematical discrepancy with the approved D0/D1 construction was found, and no stronger assumption was introduced. D2 gives genuine content to the native orbit relation: the relation is preserved independently, and its comparison with geometry is proved afterward. It never descends full Q through the unoriented segment quotient.

D3 can now reindex the archived C1 reconstruction through `intervalOrbitComponentBijection` and `intervalOrbitReconstructionBijection`. Its remaining obligations are to transfer surviving-segment support and optional boxes to interval labels, identify component membership with native orbit membership, cover associated exchanged-cell contributions using entry endpoints, and derive the orbit hull formula from the existing support decomposition and exact bounding-box theorem. Empty raw supports must retain the established optional-box convention.

These are future geometric-decoration obligations; no support/box transfer, diameter/bin promotion, local switching factorisation, hypergraph claim or LLRR-specific dynamics theorem was implemented during D2. D2 stops here for review.
