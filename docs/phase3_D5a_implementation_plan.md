# D5a — Proposed D5b implementation and review plan

2026-10-13. **Plan only. No proposed module or theorem below exists as a D5 deliverable.** Mathematical review and separate user authorisation are required before Lean implementation. The [mathematical specification](phase3_D5a_mathematical_specification.md) defines N1–N13, the three hypergraphs, explicit hypotheses and counterexamples.

## 1. Minimal viable scope and first checkpoint

Recommend first authorising **D5b.1 only**: canonical old visits/arc identities and the universal flanking routing equations on the preserved interval carrier. This is useful general Truchet mathematics, requires no Γ, companion dynamics, hypergraph assumptions or new geometric termination condition, and directly tests the physical orientation convention.

Its concrete acceptance theorem is: for J, define its old starting visit using R_T⁻¹(s(J)), then define L and R using the other old entry at the starting/ending sites. Prove π_final(L)=J and π_final(J)=R. Define L,R from old physical incidence, never from the desired predecessor/successor. Package old visit/arc identity and retain empty/fixed cases. Verify an ordinary join, a shared parallel fixed interval and an adjacent empty segment before broadening scope.

D5b.2–D5b.5 are proposed continuations, not pre-authorised. The useful routing graph and the manuscript companion hypergraph have different targets. No final curve/hypergraph bijection is proposed for the latter.

## 2. Proposed module structure and milestones

New modules, if approved, should live under `TurmiteLean/Phase3/` with namespace `TurmiteLean.Phase3`. Preserve every existing Phase II/A–C2 source and script. New aggregate/audit infrastructure must be separate; do not append imports to the frozen `Phase2/All.lean`.

| Stage / proposed module | Deliverable and stop checkpoint | Mathematical / formal difficulty |
|---|---|---|
| D5b.1 `LocalIncidence.lean` | OldVisit=EntryPort, actual old F-arc bijection, other-arc involution; independent in/out/startVisit/endVisit; universal flanks. First minimal audited theorem checkpoint. | Low / medium: quotient lifts, entry flags, subtype inverses. |
| D5b.2 `RoutingHypergraph.lean` | Small typed finite incidence structure; vertices I, physical R_U-edge hyperedges, darts P; finite-walk connectivity; H_route/native quotient bijection. Compose with existing current curve bridge. | Low–medium / medium: inductive paths, setoids, loops, parallel edges. |
| D5b.3 `InteractionBlocks.lean` | Base permutation orbit vertices and selected end-factor incidence. Prove factor/inverse preservation, restriction bijections, surjection from final native classes, and finest common invariant blocks. | Medium / medium–high: separate quotient carriers, finite lists, represented blocks. |
| D5b.4 `StarAttachments.lean` | Explicit old γ and STAR data; D classification, unaffected companion rotations, same-piece flanks; companion-on-piece hypergraph and bipartite component correspondence. | Medium / high: old/current ownership, subset products, dependent fibres. Needs approval of modelling hypotheses. |
| D5b.5 `FlankingBoxes.lean` | Reuse D3 for final β⁺ containment. Optionally old-support transfer and conditional whole-component cell/box retention after a separate review checkpoint. | Low–medium / medium for lower bound; medium/high for old support transfer. No bins. |
| `Examples.lean`, `All.lean` | Explicit examples/negative theorems alongside each approved stage; aggregate imports only completed modules. | Finite physical examples can require medium/high certificate work. |

A prospective `FiniteIncidence.lean` may be split out of RoutingHypergraph if genuinely reused by interaction blocks. Avoid an abstract general hypergraph library before the first physical theorem. Existing `Bijection`, `FinitePorts`, `HasCardinality`, `List`, `Setoid` and `Quotient` infrastructure suffices. No concrete Mathlib requirement is identified.

## 3. Dependency graph

Solid arrows are proved-library inputs or planned direct prerequisites; dashed arrows are optional later scopes requiring review. All D5 nodes are proposals.

```mermaid
flowchart TD
  D1[D1 canonical S-edge endpoints] --> V[D5b.1 old physical visits and flanks]
  A1[C1 physical arc identities] --> V
  D4[D4b current pairing and local factors] --> V
  V --> R[D5b.2 actual routing incidence]
  D4 --> R
  D2[D2 and D4b native orbit reconstruction] --> R
  D4 --> H[D5b.3 general interaction blocks]
  R -. shared finite path infrastructure .-> H
  H --> S[D5b.4 marked Gamma and companion hypergraph]
  V --> S
  G[Explicit Gamma and STAR hypothesis] --> S
  V --> B[D5b.5 final flanking box lower bound]
  D3[D3 exact final support and boxes] --> B
  S -. companion interpretation .-> B
  C1[C1 segment support and C2 transport] -. old support transfer .-> K[Conditional whole-component retention]
  B -. optional later checkpoint .-> K
  S -. separate authorisation and topology package .-> P[Jordan sides and chords]
  S -. missing dynamic selection bridge .-> L[LLRR-specific participants]
```

P and L are boundaries, not proposed D5b implementation tasks. No D6/origin/Lost/Born° or scaling work is included.

## 4. Proposed types and signatures

These are **signatures for review**, without proof bodies; they are not Lean files, kernel declarations or assumptions already in the library. Naming can change during approved implementation, while the mathematical domains/hypotheses must not silently change.

Local notation in this section:

- T,F,h are the frozen-style configuration, full finite exchange set and termination proof.
- I=`Phase2.Interval T F h`, E=`Phase2.EntryPort F`, X=`Phase2.ExitPort F`.
- π_U=`Phase2.currentSuccessor T F h U`; O_U=`Phase2.CurrentIntervalOrbitClass T F h U`.
- e,s,j are the existing entry-end, exit-start and entry inverse maps.
- R_T is the actual old local matching; all U-curve statements additionally use `SequentialRepairing.AgreeOutside T U F`.
- Proposed incidence connectivity is a new finite walk relation, never an alias for native orbit equivalence.

### D5b.1 — independent local incidence (N1–N3)

```text
OldVisit (F : ExchangedCells) : Type := Phase2.EntryPort F
OldArcInF (T : Configuration) (F : ExchangedCells) : Type
  := { a : T.Arc // F.Contains (T.arcCell a) }
oldVisitArcBijection (T : Configuration) (F : ExchangedCells)
  : Bijection (OldVisit F) (OldArcInF T F)
otherOldArc (T : Configuration) (F : ExchangedCells)
  : OldArcInF T F → OldArcInF T F
other_old_arc_involutive (a : OldArcInF T F)
  : otherOldArc T F (otherOldArc T F a) = a
other_old_arc_distinct (a : OldArcInF T F)
  : otherOldArc T F a ≠ a
incomingOld (T F h) (v : E) : I := j v
outgoingOld (T F h) (v : E) : I :=
  (Phase2.intervalStartBijection T F h).invFun
    ((Phase2.currentPairingBijection T F).toFun v)
oldStartVisit (T F h) (J : I) : E :=
  (Phase2.currentPairingBijection T F).invFun (s J)
leftOldFlank (T F h) (J : I) : I :=
  incomingOld (Phase2.oppositeEntry F (oldStartVisit J))
rightOldFlank (T F h) (J : I) : I :=
  outgoingOld (Phase2.oppositeEntry F (e J))
old_visit_flanks (v : E) : π_T (incomingOld v) = outgoingOld v
final_flanking_predecessor (J : I)
  : π_final (leftOldFlank J) = J
final_flanking_successor (J : I)
  : π_final J = rightOldFlank J
```

Omitted T,F,h arguments in the last lines follow the notation above; actual declarations must expose them in the printed inventory. α/otherOldArc use only T,F; interval lemmas require h. Prove α bijection by the unique entry endpoint of actual **internal** arcs, and involution by `Side.opposite_involutive`. Use the complementary actual pairings for both flank equations. Do not define outgoingOld as π_T incomingOld, or leftOldFlank as π_final's inverse; those would erase the intended proof content. No Γ or boxes enter this checkpoint.

### D5b.2 — routing incidence (N4)

```text
RoutingVertex (T F h) := I
RoutingEdge (U : Configuration) (F : ExchangedCells)
  := (SequentialRepairing.localMatching U F).Edge
RoutingDart (F) := F.Port
routeVertexOf (p : F.Port) := (SegmentExtraction.matching T F h).edge p
routeEdgeOf (p : F.Port) := (SequentialRepairing.localMatching U F).edge p
RouteConnected T F h U : I → I → Prop
route_connected_iff_native (A B : I)
  : RouteConnected T F h U A B ↔ Phase2.CurrentIntervalOrbit T F h U A B
routeOrbitBijection T F h U
  : Bijection (RouteComponent T F h U) O_U
routeAffectedBijection T F h U (agree : AgreeOutside T U F)
  : Bijection (RouteComponent T F h U) (F.AffectedComponents U)
```

Connectivity arises from incidence-walk constructors. Prove each physical R-edge has exactly one entry dart and two possibly repeated interval incidences; then use the actual successor formula. The native equivalence exists before this graph and remains independent. The curve bijection is composition with the frozen current reconstruction, not a new geometric proof.

### D5b.3 — interaction blocks (N5–N7)

Let selected sites be a duplicate-free sublist A of F.cells, U₀ the base configuration, U_A its A-toggle, and H_site the independently defined incidence graph on O_U₀. Define blockOf(I) as the H component of class_U₀(I).

```text
interaction_base_invariant (J : I) : blockOf (π_U₀ J) = blockOf J
interaction_factor_invariant (x ∈ A) (J : I)
  : blockOf (Phase2.intervalEndSwitch T F h x J) = blockOf J
interaction_final_invariant (J : I) : blockOf (π_U_A J) = blockOf J
interaction_inverse_invariant (J : I)
  : blockOf (Phase2.currentPredecessor T F h U_A J) = blockOf J
nativeToInteraction : O_U_A → InteractionComponent
native_to_interaction_surjective
  : ∀ κ, ∃ O, nativeToInteraction O = κ
interactionRestriction (κ : InteractionComponent)
  : Bijection {J : I // blockOf J = κ} {J : I // blockOf J = κ}
interactionOrbitDecomposition
  : Bijection O_U_A
      (Sigma (fun κ => NativeOrbitClass (interactionRestriction κ)))
```

For a generic helper use an arbitrary finite A-type and a base `Bijection A A`, with explicit independent transpositions/support pairs; do not assume block invariance as input. The physical instantiation reuses end-factor support/product theorems. H4 should quantify over any setoid ρ with `∀ J, ρ.r J (π_base J)` and `∀ x ∈ A, ∀ J, ρ.r J (τ_x J)`, then conclude that generated interaction connectivity implies ρ. These hypotheses fix every block setwise; equivalence-relation automorphism invariance alone is insufficient. Do not promise a bijection O_U_A↔InteractionComponent.

The optional forest theorem N13 must use the **site multigraph**, counting repeated edges and loops, rather than a deduplicated hyperedge support set. Define its forest predicate independently as absence of a nonempty closed incidence walk using pairwise distinct edge IDs; this excludes one-edge loops and two-edge parallel cycles. A proposed signature is:

```text
interaction_forest_one_orbit
  (forest : SiteMultigraphForest baseOrbit siteEndpoints) (J K : I)
  (sameBlock : blockOf J = blockOf K)
  : Phase2.CurrentIntervalOrbit T F h U_A J K
```

Induct on a forest edge order: each new edge connects two different prefix blocks, each already carrying one cycle, so the transposition joins them. Counterexamples to omitting forest are C1 and a loop/split. This optional theorem is not part of the first implementation scope.

### D5b.4 — marked companion model (N8–N10)

```text
OldOrbit (T F h) := O_T
ownerOld (J : I) := Phase2.currentIntervalOrbitClass T F h T J
StarAttachmentData (T F h) : Type
  -- fields: gamma : OldOrbit; every F-cell has an old gamma entry
SelfSite (data) := {x : F.CellIn // both old entry owners equal data.gamma}
SingleSite (data) := {x : F.CellIn // exactly one old entry owner equals data.gamma}
Companion (data) := {K : OldOrbit // K ≠ data.gamma}
self_only_preserves_gamma (J : I) :
  ownerOld J = gamma ↔ ownerOld (π_U_D J) = gamma
companion_rotation_unchanged (J : I) (nonGamma : ownerOld J ≠ gamma)
  : π_U_D J = π_T J
single_site_flanks_same_piece (x : SingleSite data)
  : Phase2.CurrentIntervalOrbit T F h U_D (gammaIncoming x) (gammaOutgoing x)
pieceSiteComponentBijection data
  : Bijection (InteractionComponent U_D (F ∖ D)) (CompanionHypergraphComponent data)
```

The structure has only γ and physical old-incidence STAR data. Do not add fields asserting unchanged companions, same-piece flanks, locality, final reconstruction or a desired hypergraph equivalence. Derive them. U_D is a full-F current configuration, not a re-extracted D carrier. Resolve the typed decomposition of base classes into Γ pieces versus intact old companions, and nonempty companion-site fibres, before defining the reduction map.

Exact direct Γ-flank theorem N10 can use the weaker two-endpoint ownership conditions instead of global STAR: oldOwner(J)=K≠γ and the other old entry at each endpoint site has owner γ. Prove both L and R have old owner γ. This avoids importing a lap hypothesis into a reusable local lemma.

### D5b.5 — final box lower bound and optional retention (N11–N12)

```text
flankingBox (J : I) : BoundingBox.OptionalBox
  -- hull of raw boxes of L,J,R and points cell(s J), cell(e J)
flanking_box_below (O : Phase2.IntervalOrbitClass T F h) (J : I)
  (member : Phase2.InOrbit T F h O J)
  : BoundingBox.Below (flankingBox J) (Phase2.orbitBox T F h O)
old_owner_support_decomposition (K : OldOrbit) (c : Cell)
  : oldPhysicalSupport K c ↔
      (∃ J, ownerOld J = K ∧ Phase2.IntervalSupport T F h J c) ∨
      (∃ v, ownerOld (incomingOld v) = K ∧ v.val.cell.val = c)
retained_old_support (K : OldOrbit) (O : Phase2.IntervalOrbitClass T F h)
  (retains : ∀ J, ownerOld J = K → Phase2.InOrbit T F h O J) (c : Cell)
  : oldPhysicalSupport K c → Phase2.OrbitSupport T F h O c
```

Define oldPhysicalSupport through the frozen old current reconstruction; define its finite box by the existing support-box calculus after proving finiteness. The support-decomposition statement is a required new theorem, not a field or an axiom. Review whether a direct finite-arc proof or C1 unswitch/transport proof is smaller. No assumptions of strictly enlarged support/box or bin growth may be hidden in retained_old_support. No arbitrary-current box theorem is required for the minimal final lower bound.

## 5. Proof obligations and risk register

| Risk | Required response |
|---|---|
| Define graph connectivity to equal the target orbit relation | Use physical incidence darts and finite paths first; prove equivalence separately. |
| Define out/L/R from the desired successor | Use old R_T and the existing endpoint bijections independently. |
| Collapse two local arcs into a cell ID | Keep old/current arc types and entry-side site visits; use `arc_eq_iff`. |
| Choose Γ from an unmarked permutation | Supply γ explicitly and state STAR conditionally. No origin/walker selector is introduced. |
| Assume h implies STAR or a single Γ in separated examples | Test general graph without STAR; reject that inference. |
| Use a new partial-F interval carrier | Keep I(T,F,h) through every U_D and subset stage. |
| Count full-Q classes as pieces/curves | Use native entry-labelled classes, including fixed points; retain the factor-of-two fibre only where intended. |
| Conflate H_route and H_piece | Exact native correspondence only for route incidence. For piece hypergraph prove a surjection/restriction theorem. |
| Call blocks the coarsest common invariant partition | Prove they are the finest common invariant blocks of base and remaining factors individually. |
| Claim D-first blocks invariant at every chronological stage | Scope to D-first intermediates; retain the frozen singleton counterexample. |
| Drop loops, unary edges, repeated sites or empty labels | Preserve typed darts and all vertices; deduplicate only the logical connectivity relation, with an explicit theorem. |
| Treat same-family and mixed factors identically | Reuse separate end/start families and the existing noncommutation counterexample. |
| Infer boxes/current dynamics from incidence alone | Require raw boxes/support and exact final D3 membership. No bins or statistics. |
| Introduce Jordan assumptions for algebraic locality | The finite factor proof suffices; topology is a separate later package. |
| Whole-retention proof silently assumes an old/current box API | Make the old-owner support transfer explicit and stop for review if it needs stronger hypotheses. |

All numerical/signature counts refer to declarations/records, not counts of independent mathematical results. No stronger termination, global finite-support, planar embedding or LLRR reachability assumption may be inserted to rescue a failed proposed result without review.

## 6. Tests, checkpoints and audit architecture

At each approved stage compile the relevant new module and its aggregate, then kernel-audit both declared and generated constants. Preserve the 871-file v2 snapshot and both annotated release tags. Do not modify the old verifiers or frozen inventories; create a separate future Phase III audit entry point after explicit implementation authorisation.

A future Phase III audit must discover nested `TurmiteLean/Phase3` modules, enumerate exact declaration names/kinds/types, import its aggregate, audit transitive dependencies and generated constants, scan all nested proof sources/probes, and reject placeholders/custom assumptions/unsafe escapes. Permitted foundations remain `propext`, `Classical.choice`, `Quot.sound`. Compare every old Phase II/A–C2 entry individually and all frozen file hashes. Writes go to a new authorised evidence area or ignored outputs, never into historical evidence or reference trees.

| Checkpoint | Meaningful controls |
|---|---|
| C1 local incidence | Empty F; one-cell join; one-cell split/parallel fixed interval; actual opposite-entry identity; adjacent empty segment. Test input/output endpoints independently, not only a restatement of definitions. |
| C2 routing graph | A loop with repeated vertex incidence; two parallel arc edges; separated cells; shared-cell distinct arcs stay in separate components. Check native relation via independently enumerated successor tables. |
| C3 interaction blocks | An isolated base orbit; repeated two-site attachment; inverse as well as forward preservation; final two-orbit/one-block counterexample is compulsory. |
| C4 marked model | STAR input accepted explicitly; separated case without global Γ is rejected by that model but retained by the general graph; two singly passed flanks in one D-piece; D-first versus earlier-stage counterexample. |
| C5 geometry | Empty raw interval boxes; indispensable exchanged-cell contributions; same permutation/different raw boxes; actual attachment without box enlargement; compare exact independent physical supports. |

Certificate C1 (two-site), C2 (same matchings/different boxes) and C3 (no box growth) in the specification are new computed/paper examples. They are not presently Lean theorems. Future kernel certification must use the concrete global checkerboard configurations plus stated finite tile toggles, enumerate all first returns, and enumerate actual old/new directed arc periods. It must not replace them with an arbitrary supplied S or expected orbit assignment. The frozen example names/types remain existing verified evidence.

Stop conditions for future implementation: any counterexample to N1–N12 as stated; any need for a stronger hypothesis; a failure to define companion reduction without a hidden Γ/STAR field; unexpected historical file/tag/inventory changes; a failing kernel dependency/placeholder scan; or a requirement to edit a protected tree. N13 is optional and may be dropped or reformulated only in its own reviewed scope. Failure of H_piece/orbit equality is already documented and must not be “fixed” by defining each hyperedge to be a final orbit.

## 7. Scope for review

Approve the first generic local checkpoint before broader structures. Routing-component reconstruction is a realistic second step. Finite interaction locality can then formalise the valid substance of P4 without claiming one curve per block. The Γ-labelled reduction requires explicit participant data; final flanking boxes reuse D3. Whole retention needs its own support-transfer checkpoint. No evidence in this specification authorises D5b, topology/scaling work, a Mathlib dependency, a commit or a tag.

## Verification and final Git state — 2026-10-13

The initial branch `phase2-interval-permutation`, clean HEAD `e6121550c13ce1729e5210407831416f4d57f4ba`, both annotated tag objects/targets and all 871 committed blobs matched before work. The authorised branch `phase3-D5-attachments-spec` was then created from that exact commit. Neither release tag was moved.

Fresh baseline verification used:

```sh
python3 docs/phase2_closure_evidence/audit_archive.py --root . --out .lake/phase3_D5a/baseline_audit
```

It passed all **59 commands**, every exit code 0: `lake build TurmiteLean.Phase2.All` (48 jobs), `lake build` (35 jobs), individual module compiles, independent exact type probes, `lake env lean scripts/phase2/KernelAudit.lean`, archived `scripts/KernelAudit.lean` / `scripts/TheoremStatements.lean`, and `python3 scripts/verify_preserved_milestones.py`, plus source/dependency/preservation scans. It reported 466 Phase II names, 341 theorems, 2114 combined records, 562 additional/generated types, all 238 D3 named types and 1830 D3 records, and 18 physical-example groups. Original 738 signatures and 1552 records were reproduced byte-identically. Fresh Phase II signature and combined-audit text also matched the frozen outputs byte-for-byte. Foundations remained only `propext`, `Classical.choice`, `Quot.sound`; no external Lake packages.

Neither historical writer wrapper was run. All new audit output, finite calculations and temporary analysis tools are in ignored `.lake/phase3_D5a/`, within this project. They are verification/analysis artefacts, not new Lean implementation or non-ignored deliverables. The concrete successful inputs/walks are retained in the specification for durable review.

The D5a baseline audit summary SHA-256 is `a44deba3361234b743252de9b226625a17ab97cb60907af0e15d5e455aeecb15`. Relevant frozen inventory hashes:

| Inventory | Unchanged SHA-256 |
|---|---|
| `docs/phase2_D4b_evidence/final/Phase2StatementChecks.txt` | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` |
| `docs/phase2_D4b_evidence/final/combined_kernel_audit.txt` | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` |
| `docs/closure_evidence/c2_theorem_statements.txt` | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| `docs/closure_evidence/c2_kernel_axiom_audit.txt` | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` |

Read-only integrity checks used `git ls-tree -r --name-only -z HEAD` (871 paths), per-file `git show HEAD:PATH` byte comparison and an ignored preflight SHA-256 map. All 871 committed files still match those hashes/blobs after the specification calculations and document creation. No Lean source, verifier, historical evidence or manuscript was modified. Six protected-reference hashes also match their preflight values; no operation was executed in either protected directory.

Both tags remain annotated:

| Tag | Object | Target |
|---|---|---|
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |

Final `git status --short` is exactly:

```text
?? docs/phase3_D5a_implementation_plan.md
?? docs/phase3_D5a_mathematical_specification.md
```

Tracked/staged diffs are empty; HEAD remains the v2 commit. Only these two Markdown documents are non-ignored additions. Addition-equivalent read-only Git whitespace checks on both documents pass with no diagnostic. No staging, commit, tag, rebase, merge or push occurred; no D5b/D6/scaling implementation began. Final file/status checks are rerun after completing these appendices; the baseline build need not be repeated because no mathematical or verification input has changed.
