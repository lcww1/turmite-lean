# Phase II D0 — Interval-permutation implementation plan

2026-10-11. **For review only.** This plan does not authorise or begin D1. The mathematical definitions, paper proofs and manuscript qualifications are in [phase2_D0_mathematical_specification.md](phase2_D0_mathematical_specification.md).

## 1. Recommended starting point

Begin with the concrete geometrically extracted S-edge type and the existing `TruchetOrientation.isEntry`. Build a unique-entry-end bijection, restrict Q to entries, and transport that restriction to intervals. This is the corrected §12gm convention and avoids the ill-defined quotient `[p]_S ↦ [Q(p)]_S`.

Keep interval orbits defined by iterates of the resulting bijection. Prove their correspondence with skeleton components before composing the archived B2 reconstruction. Transfer C1's support and exact-box theorem by reindexing. Do not introduce Γ, companions, lap visits, origin selection, bins or topology into this initial interface.

The general hypotheses remain `T : Configuration`, `F : ExchangedCells`, and `h : SegmentExtraction.Terminates T F`. Compatible entry/exit flips are derived from C2, not an extra geometric assumption. Any generic helper on abstract matchings must state its supplied Boolean colouring and flip laws explicitly; it must not assume the orbit correspondence being proved.

## 2. Minimal proposed module structure

All paths below are **future proposals; none is created in D0**. Use the namespace `TurmiteLean.Phase2` and the repository's existing `Bijection`, `FinitePorts`, `HasCardinality`, `Setoid` and `Quotient` conventions. Do not refactor the archived library to obtain generic APIs.

| Proposed module | Milestone | Main responsibility / imports |
|---|---|---|
| `TurmiteLean/Phase2/EntryPorts.lean` | D1 | Entry/exit subtypes, flip wrappers, unique-entry normalization and S-edge/entry bijection; imports C2 `TruchetOrientation` and B1 `GeometricSkeleton` |
| `TurmiteLean/Phase2/SegmentPermutation.lean` | D1 | Q_E/Qinv_E, interval successor/inverse, conjugacy and native powers/orbits; imports `EntryPorts` and A `OrbitCorrespondence` |
| `TurmiteLean/Phase2/IntervalOrbitReconstruction.lean` | D2 | Native interval-orbit/component equivalence, orbit-pair comparison, B2 composition and counts; imports `SegmentPermutation`, `ReconstructionBijection` and existing finite-cardinality tools |
| `TurmiteLean/Phase2/IntervalGeometry.lean` | D3 | Raw interval support/box, endpoint decoration, orbit-support equivalence and exact hull transfer; imports D2 and C1 `BoundingBoxReconstruction` |
| `TurmiteLean/Phase2/IntervalSwitches.lean` | D4 | Local port factors, entry/interval transpositions, commutation and fixed-full-F partial factorisation; imports D1/D2 and `SequentialRepairing`, with C2 for event comparisons |
| `TurmiteLean/Phase2/IntervalIncidence.lean` | D5 | Reviewed labelled participant/site data, D-pieces, finite incidence components and invariant interval blocks; imports D2/D4; optional box corollaries import D3 |
| `TurmiteLean/Phase2/All.lean` | Incremental | Separate Phase II aggregate import; preserves the archived `TurmiteLean.lean` root |

Prefer two D1 modules and one each for D2/D3 initially. Put the few required native-orbit helpers in `SegmentPermutation` unless actual reuse warrants a separate generic module. Do not build a broad permutation framework or hypergraph library in advance. Distinguish an abstract matching example from a proved geometric realisation.

The standard Lean library and the repository's current list/quotient infrastructure suffice for D1–D4 as specified. **No Mathlib dependency is proposed.** If later Jordan/planar embedding work needs a concrete theorem or API, identify it and seek approval before changing dependencies or widening scope.

## 3. Dependency diagram

```mermaid
flowchart TD
  A["A: matching edges and two Q-orbits"] --> D1["D1: entry ends and interval successor"]
  B1["B1: extracted S and 2M segments"] --> D1
  C2O["C2: entry/exit flip identities"] --> D1
  D1 --> D2["D2: interval-orbit / component bijection"]
  B2["B2: independent affected-curve reconstruction"] --> D2
  D2 --> D3["D3: interval boxes"]
  C1["C1: exact support and hull reconstruction"] --> D3
  D1 --> D4["D4: local factors and partial exchanges"]
  D2 --> D4
  C2S["C2: fixed-F intermediate surgery and ledger"] --> D4
  D4 --> D5["D5: incidence and invariant blocks"]
  D2 --> D5
  LABELS["Reviewed finite participant/site labels"] --> D5
  D3 --> BOX["Optional box corollaries of incidence"]
  D5 --> BOX
  LLRR["Separate LLRR lap/origin bridge"] -.-> LABELS
  TOPO["Separate planar/Jordan programme"] -.-> CHORDS["Same-side chord statements"]
```

D3 and D4 can follow D2 independently as mathematical dependencies; this is not an instruction to delegate or implement them in parallel. The suggested numbering is retained. Planar topology and LLRR interpretation are separate gates, rather than implicit prerequisites of the general D1–D3 theorem.

## 4. D1 — Entry/exit and successor construction

**Goal.** Define a canonical bijection on the already extracted 2M S-edges, with forward successor agreeing with P3.

1. Define `EntryPort` and `ExitPort` using the archived geometric flag. Derive the old and new local matching flip wrappers from `internal_entry` and the physical matching definitions; reuse `segment_entry` for S.
2. Lift `n(p)=p` for an entry and `n(p)=S(p)` for an exit through the S-edge quotient. Prove unique entry endpoints and `intervalEntryBijection`, with no arbitrary representatives.
3. Define `Q_E` and its inverse, then `segmentPermutation=e⁻¹∘Q_E∘e`. State its explicit endpoint formula `edge_S(R(end I))`, and both inverse laws.
4. Prove end conjugacy to Q_E and start conjugacy to Qinv_X. Prove native powers and the common-forward-iterate orbit setoid, independently of G-connectivity.
5. Obtain the 2M entry-port cardinality by transporting the already proved S-edge cardinality; handle the empty carrier without a separate positive-M assumption.
6. Establish the local physical routing statement for two old arcs without Γ/companion terminology. Preserve empty interval indices and include fixed points for shared S/R edges.

**Exit checkpoint.** Review the direction and the quotient lift before authorising D2. The definitions may use noncomputable interfaces already present in B1, but their orientation must be unique. No hypothesis may assert one orbit per curve. Verify the eight-port counterexample as an abstract example only if such an example is subsequently authorised for Lean; do not claim it is a lattice extraction.

**Difficulty.** Mathematical: low after D0. Formalisation: moderate, mainly quotient invariance, subtype inverse laws and transporting powers. The main risk is choosing start labels and accidentally using Q instead of Qinv, or declaring `Q̂` through component representatives.

## 5. D2 — Orbit reconstruction

**Goal.** Prove `Bijection IntervalOrbitClass (F.AffectedComponents (F.switchConfiguration T))` under the same h.

Prove `entry_orbit_iff_connected` by A's `connected_iff_two_orbits` and colour preservation. Its second full-orbit alternative is excluded by entry/exit parity. Normalize arbitrary ports to show every component has an entry, then lift the equivalence to orbit/component quotient types. Compose with `Reconstruction.reconstructionBijection`, retaining its independently defined target.

Add the comparison with `G.OrbitPair` through `componentOrbitPairBijection`, and finite count corollaries `c(Q̂)=c(G)` and `c(Q)=2c(Q̂)`, with fixed points included. Add an explicit membership theorem for a geometric segment in the component of an interval orbit; it is the principal D3 input.

An intermediate-tiling extension may use the same S and `SequentialRepairing.intermediateBijection` under `AgreeOutside T U F`. It should be a small extension of the proved oriented-graph result, not a reconstruction reimplementation. It must count every class meeting **full F**, including components untouched by the switched subset.

**Exit checkpoint.** The maps on representatives must agree with the existing B2 port map. Review F empty, shared S/R edges and singleton interval orbits. Confirm the proof does not require all lattice components to be finite or identify the target with Born°. An abstract oriented-matching helper can establish the structural bijection without finiteness; count corollaries use the actual finite carrier.

**Difficulty.** Mathematical: low to moderate. Formalisation: moderate, dominated by quotient comparison and relation transport. Existing normal forms avoid a new cyclic enumeration proof. Numerical cardinality statements may be the longer part and can follow the structural bijection in a separately checked substep.

## 6. D3 — Interval-box reconstruction

**Goal.** Transfer the archived C1 theorem to the native interval-orbit carrier, preserving raw and decorated boxes as separate definitions.

Define `intervalSupport` and `intervalBox` by `segmentEdgeBijection`; use `SegmentGeometry.box_exact` and `empty_box`. Define associated exchanged cells through the orbit's own R-edges and their actual arc ownership. Prove interval-orbit membership is equivalent to C1's `SegmentIn`, and that the start/end endpoint cells cover precisely that component's exchanged support.

First establish the raw interval-box plus exchanged-point hull. Then establish the single β̂-decoration hull by exact support equality and `BoundingBox.exact_unique`, or by an equality with C1's `skeletonBox`. Keep finite-list enumerations exhaustive, permit repetitions and use hull idempotence/exactness. Never add all F-cells to every orbit, identify curves by a cell alone, or assign a point box to a raw empty segment.

**Exit checkpoint.** Include empty raw intervals, all-F curves, shared cells with different arc ownership and enumeration independence. Compare the theorem to `BoundingBoxReconstruction.bounding_box_reconstruction`; its proof should transfer that result rather than repeat first-return extraction or arc decomposition.

**Difficulty.** Mathematical: low to moderate. Formalisation: moderate; the main work is matching quotient membership and endpoint support sets to C1's exactness interfaces. No continuous arc geometry is needed.

**Bin boundary.** The reviewed specification states the inclusive diameter and threshold mathematically. The first D3 implementation should stop at optional integer boxes and extrema. A separate approved arithmetic subtask can later define positive diameter/bin functions and prove threshold monotonicity. Do not include one-octave promotion, a statistical law or the full P5 companion interpretation in D3.

## 7. D4 — Corrected local permutation factorisation

**Goal.** Express the existing physical switches as commuting local permutation factors, on the fixed full-F representation.

Define the full-port factor τ_x to be the identity away from x and side-opposite at x. Prove from the two complementary physical tiles that it is the local factor `R_old∘R` and the double transposition on the two entries/two exits. Distinct cells give disjoint port supports, hence commuting factors. Supply the finite-product/permutation composition lemmas needed by the repository's custom `Bijection` interface.

Restrict τ_x to entries and conjugate through e to `σ_x` on intervals. It swaps exactly the two interval indices whose **ends** are the entries at x. Prove its involution/transposition character and pairwise commutation. Establish `Q̂_new=Q̂_old∘∏σ_x`, including partial exchanges with U new at F′ and old at F\F′. Do not extract a changing carrier on F′.

If the cycle-count transposition theorem is included, prove it independently and compare its same-entry-orbit split criterion with the already proved C2 physical criterion. The ledger and individual total order independence remain archived results; no need to re-prove them through factorisation. A later piece-count corollary applies only after specifying the designated old Γ orbit and the D factors.

**Exit checkpoint.** Review right-composition order, distinct end-labelled supports, old/new tile complements, and the full-F partial representation. Do not derive physical ±1 merely from two transpositions and paired full orbits; the entry restriction is essential. No Γ participant claim is silently inferred from an arbitrary exchanged set.

**Difficulty.** Mathematical: moderate. Formalisation: moderate to high because finite transposition orbit splitting/merging and product APIs are new finite combinatorics. Algebraic factorisation itself is easier than a complete cycle-count proof. Split D4 into factorisation first and count/criterion transfer second if needed.

## 8. D5 — Reviewed attachment and hypergraph structure

**Goal.** A finite incidence theorem under explicitly reviewed participant/site data. The LLRR interpretation remains a separate bridge.

Before implementation, specify a designated nonempty old Γ interval orbit, the other designated companion orbits, and singly/doubly passed site data **from old arcs and cell incidence**, not from desired new components. Require that every F-cell has an old arc on Γ. D consists exactly of cells whose two old arcs lie on Γ; at each other cell the second old arc lies on its uniquely designated companion. Account for all sites and interval indices. This is an additional participant hypothesis for the conditional D5 statement, not a consequence of general termination. Actual identification of these data with an LLRR lap is unformalised.

Define Γ's pieces using Q̂_D on Γ's intervals. Companions stay intact under D-only switching. At a singly passed site the unchanged Q̂_D successor sends the incoming Γ-interval to its outgoing neighbour, so the flanking intervals lie in the same piece, including empty intervals and coincident flanks. Use this as a proved lemma, not a definition of a piece.

Prefer a finite bipartite incidence graph with piece vertices and companion vertices; prove equivalence to the intended hypergraph if needed. Incidence at a site determines which piece and companion are linked. Prove its component blocks are invariant under Q̂ and correspond to unions of final affected curves. Each block may contain several final Q̂-orbits.

If claiming exact connectivity, state the relation explicitly. A plausible finite target is the equivalence generated by old D-piece/companion orbit membership and the remaining local switch links, rather than equality with the final Q̂ orbit relation. Stability under the individual factors can identify the appropriate invariant partition; the product alone can have a finer orbit partition.

Transfer per-orbit boxes after invariance. Count final affected orbits per block; optional bin histograms require a separately reviewed bin definition. Subtract the origin exactly once only after an origin/population bridge, or define local quantities already excluding it. Blocks partition interval and half-edge labels; they can share physical F-cells through different arcs.

**Exit checkpoint.** Review isolated pieces, a companion with one site, repeated incidence to the same piece, empty flanking intervals, different blocks sharing a D-cell, and a block containing multiple born curves. Review the distinction between incidence connectivity and final curve connectivity before writing an equivalence theorem.

**Difficulty.** Mathematical: moderate to high until the participant and connectivity specification is settled. Formalisation: high relative to D1–D3 because finite incidence/component infrastructure and site-label bridges are new. Conditional finite incidence is feasible without topology; same-side chord/Jordan claims are separate work of materially greater scope.

The corrected `q=1+s₂−2j_D` is a candidate finite ledger corollary once Γ/D participation is proved. Do not use `q=s₂+1` or presume every D operation splits. An equivalence with a noncrossing chord diagram needs a precise combinatorial diagram theorem; relating diagram sides to the lattice needs additional planar topology. These are not automatic D5 deliverables.

## 9. General results and manuscript-specific gates

| General Truchet / finite target | Additional bridge before an LLRR claim |
|---|---|
| Canonical interval successor under termination | Agreement with the specified frozen traversal, already reflected in the entry convention; lap-specific visit names still need data |
| One orbit per affected reconstructed curve | `Affected_new = Born° ⊔ {Γ_new}` and old Lost/companion identification |
| Exact integer orbit boxes | Nonblank/parity eligibility and the manuscript's diameter-bin census definitions |
| Physical local factors and full-F partial exchanges | Proof that the chosen exchanged set and site data are those of the lap |
| Incidence block invariance for reviewed finite labels | Γ, D, companions and sites from the actual trajectory |
| Conditional histogram additivity | Origin participation/selection, M≥1 branch, Fresh convention if used |

Finite rotor-support closure, analytic planar/Jordan embeddings, same-side chord statements, probabilities of interval boxes/hypergraphs, one-octave concentrations and exponent/statistical closure are outside this sequence unless separately authorised. The referee's external proofs and enumeration results inform the specification but do not count as kernel verification.

## 10. Verification, integrity and review gates

The baseline checks **before** branch creation passed: archived HEAD and annotated-tag target, clean tree, all 106 committed file contents, `lake build` and the full verifier. Lean remains 4.34.1; build reports 35 jobs, 738 named signatures and 1,552 kernel dependency records. Frozen C2 inventory bytes and generated statement checks were preserved.

D0 must end with exactly two new untracked documentation paths:

- `docs/phase2_D0_mathematical_specification.md`
- `docs/phase2_D0_implementation_plan.md`

All 106 archived tracked files must remain byte-identical, including mathematical sources, verification scripts, current/frozen inventories and historical evidence. HEAD must remain `c47a5eae91281790758b73ae1269d6a3f1386300`; the original annotated-tag object and target must remain unchanged. D0 creates no commit or tag, stages no documentation, and performs no push. The only Git state change is the explicitly requested working branch. Current verification logs reside in ignored `.lake/phase2_D0_verification/`.

After authorisation for each subsequent milestone:

1. Review the exact hypotheses, carrier and direction before substantial proofs. D1's entry-end formula is the initial mathematical gate; D5 requires another site/incidence specification gate.
2. Compile each substantial new theorem file and run the relevant Lake build plus the archived verification. Keep the old theorem inventory and transitive dependency records as a preservation baseline.
3. Add a **separate approved Phase II verification entrypoint** that imports and audits the new modules. The archived verifier scans top-level `TurmiteLean/*.lean` and its old root imports; it does not automatically audit nested Phase II sources. A passing archived suite alone would not certify D1–D5.
4. Preserve every archived signature and dependency record when the new Phase II inventory grows; compare the old entries individually, rather than demanding byte equality of a combined inventory containing new declarations. The archived suite and its frozen files should remain separate and unchanged.
5. Scan all new Phase II Lean sources, including nested modules, for forbidden proof placeholders and run their own kernel dependency audit. Use the same standard trusted foundations; no `native_decide`, custom unproved assumptions or equivalent proof escapes.
6. Record theorem statements, assumptions, manuscript correspondence and limitations. Distinguish directly reused A–C2 results from new accepted proofs and paper-only consequences.
7. Obtain explicit approval before creating any new commit, changing dependency policy or enlarging scope. The archival tag is immutable.

No source or verification-script edits are authorised by this planning document. Proposed future modules and a separate Phase II verification entrypoint require the subsequent milestone authorisation.

## 11. Main risks and mitigation

| Risk | Mitigation / review question |
|---|---|
| Descending Q through S without congruence | Use entry normalization first; exhibit the eight-port obstruction |
| Wrong direction under start/end labels | Prove both conjugacy identities; start traversal uses Qinv_X |
| Circular orbit/component definitions | Use native Q̂ iterates, then A's relation equivalence, then B2 composition |
| Arbitrary orientations concealed in choices | Unique entry end is a quotient-invariant normalization; never choose one full orbit per component |
| Dropping empty intervals/fixed points | Preserve all 2M labels and singleton orbits; include the empty-F case |
| Stronger global finiteness or topology assumptions | Retain old termination h; no general curve closure or Jordan hypothesis for D1–D3 |
| Renaming affected curves Born or companions | Maintain the independent target subtype and explicit later dynamics gate |
| Counting a partial switched carrier | Keep full F, fixed S and full-F intermediate classes |
| Adding all exchanged cells to every orbit box | Use component-owned R-arcs and endpoint coverage |
| Box growth conflated with diameter/bin change | Keep raw span, inclusive D and threshold distinct; defer bin formalisation |
| Hypergraph block confused with a single final orbit | Prove factor invariance and specify the generated incidence relation separately |
| Claiming absolute “no finer additivity” | Specify the class of contributions/partitions; do not infer impossibility from hull nonadditivity |
| New nested modules missed by old audit | Add a separately approved recursive Phase II scan/import/audit entrypoint |

D0's recommendation is to review and approve **D1 alone** next, with the stated entry-end convention and unchanged general termination hypothesis. D2–D5 remain a dependency plan, not work begun or automatically authorised.
