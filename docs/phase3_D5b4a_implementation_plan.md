# D5b.4a — Proposed implementation plan for the marked Γ/STAR model

2026-10-14. **Plan for review only.** No proposed module, theorem, audit update or checkpoint below has been implemented. D5b.4b requires separate mathematical approval and authorisation. The accompanying `phase3_D5b4a_gamma_star_specification.md` supplies the definitions, paper proofs, counterexamples and evidence-status labels.

## 1. Recommended scope and dependency order

Implement approved D5a N8–N10 in small checkpoints: old marking/STAR, D-only restriction and pieces, companion site incidence/rotation, then the piece/site component correspondence and transfer of the already proved block decomposition. Keep the optional Γ first-return compression theorem separate. It is useful for stating the rotation action but is not necessary for the companion hypergraph locality theorem.

No extra termination condition, global finite configuration, nonempty-F assumption, Jordan theorem, Mathlib dependency or LLRR selection axiom is needed for the core. A supplied γ already excludes the empty marked case. STAR is an explicit old-arc coverage condition; it is not a consequence to be manufactured from termination.

Proposed modules, all under `TurmiteLean.Phase3`:

| Module | Scope | Minimum imports / dependencies |
|---|---|---|
| `GammaStar.lean` | Marked old native orbit, interval/visit/actual-arc owners, physical meaning, STAR, Self/Single classification and canonical entry roles | Existing `LocalIncidence.lean`; current reconstruction API already imported |
| `GammaPieces.lean` | Canonical self selection, actual U_D, γ restriction and native pieces, intact companions, full intermediate vertex decomposition, list-order transport | `GammaStar`; existing `InteractionBlocks.lean` and end-factor library |
| `CompanionIncidence.lean` | Companion sites, nonempty fibres under STAR, same-piece in/out incidence, old visit/site rotation, physical attachment equations and local γ flanks | `GammaPieces`; independent old incidence and universal flanks |
| `CompanionHypergraph.lean` | Typed piece/companion/site-dart object, independent incidence walks, bipartite identification with H_site(U_D,A), component bijection, transferred final locality and restricted orbit decomposition | `CompanionIncidence`; D5b.3 walk/quotient/restriction/decomposition APIs |
| `GammaStarExamples.lean` or small checkpoint example modules | Certify marked readings of accepted controls; certify new direction/self-join controls only when approved | Existing physical example modules, plus the new core at the checkpoint in question |
| Optional `CompanionRotation.lean` | Slot bijections θ_K, first-positive-return Ψ, its inverse and factorisation, compressed/full native orbit bijection | `CompanionIncidence`; finite bijection/subtype/native-iterate proofs |

The rotation of K **visits/sites** belongs to the core incidence interface. The optional module concerns its action on Γ slots and the orbit-compression theorem. No general graph framework is proposed merely to package these finite objects. Old definitions and verification files remain frozen.

```mermaid
flowchart TD
  LI[Accepted D5b.1 actual old incidence and routing] --> GS[1 GammaStar]
  CP[Archived current native orbit and curve bridge] --> GS
  EF[Archived end factor support and commutation] --> GP[2 GammaPieces]
  GS --> GP
  IB[Accepted D5b.3 interaction blocks and restrictions] --> GP
  GP --> CI[3 CompanionIncidence and directed site rotation]
  CI --> CH[4 CompanionHypergraph and component correspondence]
  IB --> CH
  CH --> FL[5 Transfer final orbit containment and decomposition]
  CP --> FL
  CI -. separately reviewed optional checkpoint .-> CR[Gamma slot rotation and first-return compression]
  DYN[Missing LLRR marking and selection bridge] -. outside this scope .-> GS
  GEO[Missing planar embedding and side hypotheses] -. later separate topology .-> TO[Chord statements]
  D3[Accepted exact support and boxes] -. D5b.5 requires own authorisation .-> BOX[Geometric retention and bounds]
```

Solid edges are implementation dependencies. Dashed edges mark optional or excluded work, not hypotheses secretly added to core declarations.

## 2. Common notation and exact interface conventions

Every schematic interface below exposes:

```text
T : Configuration
F : ExchangedCells
h : SegmentExtraction.Terminates T F
I := Phase2.Interval T F h
O U := Phase2.CurrentIntervalOrbitClass T F h U
class U J := Phase2.currentIntervalOrbitClass T F h U J
π U := Phase2.currentSuccessor T F h U
πinv U := Phase2.currentPredecessor T F h U
γ : O T
```

These are reviewed signatures, not new declarations or proof placeholders. Arguments written `(T F h)` below mean exactly those three parameters. An implementation may rename helpers, but must preserve the mathematical types/hypotheses and record every elaborated type in its audit.

Use `TurmiteLean.Bijection`, with `toFun`, `invFun`, `left_inv`, `right_inv`. Avoid Mathlib-style assumptions about Equiv/Finset/Fintype APIs. Existing finite carriers use `FinitePorts` and `HasCardinality`; use their image/subtype/quotient tools or small proved helpers where required. Only the trust foundations `propext`, `Classical.choice`, `Quot.sound` are permitted.

The forward direction is the existing entry-end convention. Never replace it by the exit-label full-Q direction, never descend Q through arbitrary S representatives, and never infer cyclic direction from unordered incidence. Site order is inherited from old physical traversal; no starting visit is chosen.

## 3. Checkpoint 1 — Marking, actual arc ownership and STAR

Proposed interfaces:

```text
MarkedOldOrbit (T F h) := O T
ownerOld (T F h) (J : I) : MarkedOldOrbit T F h := class T J
ownerOldVisit (T F h) (v : OldVisit F) := ownerOld (incomingOld T F h v)
ownerOldArc (T F h) (a : OldArcInF T F) :=
  ownerOldVisit ((oldVisitArcBijection T F).invFun a)

old_arc_owner_physical (T F h) (a : OldArcInF T F) :
  ((Phase2.currentIntervalOrbitReconstructionBijection T F h T
      reflexiveOutsideAgreement).toFun (ownerOldArc T F h a)).val
    = T.arcCurve a.val

Star (T F h) (γ : MarkedOldOrbit T F h) : Prop :=
  ∀ x : F.CellIn,
    ownerOld (siteInterval T F h x false) = γ ∨
    ownerOld (siteInterval T F h x true) = γ

SelfPredicate γ x := both of these equalities
SinglePredicate γ x := their exclusive disjunction
SelfSite γ := {x : F.CellIn // SelfPredicate γ x}
SingleSite γ := {x : F.CellIn // SinglePredicate γ x}
star_iff_arc_coverage (T F h γ) :
  Star γ ↔ ∀ x : F.CellIn,
    ∃ a : OldArcInF T F, T.arcCell a.val = x.val ∧ ownerOldArc a = γ
star_site_classification (T F h γ) (star : Star γ) (x : F.CellIn) :
  (SelfPredicate γ x ∨ SinglePredicate γ x) ∧
  ¬ (SelfPredicate γ x ∧ SinglePredicate γ x)
no_marked_old_orbit_of_empty (T F h γ) (empty : F.cells = []) : False
```

The existential coverage formulation is equivalent to the two distinct actual arcs because `exactly_two_old_arcs` supplies their exhaustive identity. Do not weaken coverage to “the cell has a γ label somewhere” without that bridge. Supply canonical `gammaVisit`/`companionVisit` at a Single site and prove unique γ entry, opposite visit, distinct actual arcs, same cell and non-γ owner of the other visit.

**First minimal independently reviewable theorem:** `old_arc_owner_physical`, following only the marking/owner definitions. It connects the new owner predicate to an actual old curve using the existing bijections. The next small checkpoint is `star_iff_arc_coverage` and exhaustive classification. No piece graph, optional first-return permutation or final theorem is needed to certify this interface.

Controls: empty F has no marking; both singleton choices; singleton shared two arcs have the same owner but remain distinct; C1 marked γ=[I₀] satisfies STAR at both X and Y; adjacent γ={0,3} passes while γ={1} fails at the other site. The separated blank failure may initially be a paper/finite negative control, but any claimed new kernel STAR-negative result must prove its old classification, not reuse a final separated classification as an old one.

Review gate G1: definitions genuinely use the existing **old** quotient for T and actual arc inverse; no Γ selector, locality field or desired conclusion appears in input data. All compiled controls and exact types/dependencies pass before the next module.

## 4. Checkpoint 2 — D-only preservation and pieces

```text
GammaInterval (T F h γ) := {J : I // ownerOld J = γ}
selfSelection (T F h γ) : SiteSelection F
self_selection_mem (x : F.CellIn) :
  x ∈ (selfSelection γ).sites ↔ SelfPredicate γ x
selfConfiguration (T F h γ) := selectedConfiguration T (selfSelection γ)

self_gamma_preserved (T F h γ) (J : I) :
  ownerOld (π (selfConfiguration γ) J) = γ ↔ ownerOld J = γ
self_gamma_inverse_preserved (T F h γ) (J : I) :
  ownerOld (πinv (selfConfiguration γ) J) = γ ↔ ownerOld J = γ
self_non_gamma_rotation_unchanged (T F h γ) (J : I)
  (nonGamma : ownerOld J ≠ γ) :
  π (selfConfiguration γ) J = π T J
self_non_gamma_inverse_unchanged (T F h γ) (J : I)
  (nonGamma : ownerOld J ≠ γ) :
  πinv (selfConfiguration γ) J = πinv T J

gammaRestriction (T F h γ) : Bijection (GammaInterval γ) (GammaInterval γ)
gammaPiecePower : Nat → GammaInterval γ → GammaInterval γ
GammaPieceOrbit J K := ∃ m n, gammaPiecePower m J = gammaPiecePower n K
GammaPiece := Quotient of the independently proved GammaPieceOrbit setoid
pieceOf (J : GammaInterval γ) : GammaPiece γ
gamma_piece_native_iff (J K : GammaInterval γ) :
  GammaPieceOrbit J K ↔
    Phase2.CurrentIntervalOrbit T F h (selfConfiguration γ) J.val K.val
gamma_piece_full_orbit_bijection :
  Bijection (GammaPiece γ)
    {O : O (selfConfiguration γ) //
      ∃ J : I, ownerOld J = γ ∧ class (selfConfiguration γ) J = O}

Companion (T F h γ) := {K : O T // K ≠ γ}
self_native_decomposition :
  Bijection (O (selfConfiguration γ)) (Sum (GammaPiece γ) (Companion γ))
```

**None of these signatures requires STAR.** D is defined from old γ ownership, so its factors move only that fibre even if some F cells have no γ visit. An input `SelfSelection` witness, if used internally, may assert only exact membership/Nodup; invariance must be proved. Filter F's canonical enumeration to instantiate it.

Prove preservation by two-label support before packaging the restriction. Prove inverse identities and power projection before the orbit/full-class equivalence. Show that non-γ intermediate classes equal intact old classes, using equality of forward/inverse rotations on their entire fibres. Derive full vertex coverage by quotient induction.

Reuse the proof patterns and finite native quotient utilities already in `InteractionBlocks.lean`. An optional small internal optimisation is to identify the γ fibre with the old-base/self-selection `InteractionFibre` (all selected old site edges are loops on γ), then reuse its restriction/orbit lemmas. That fibre equivalence itself must be proved; do not make a graph component or physical curve the definition of the new native relation. No large generic permutation library is justified for this checkpoint.

Order theorem: compare any two duplicate-free lists with membership exactly Self. Prove they are list permutations; use `selected_bijection_order_independent` for the current permutations, then identity-label quotient transport for pieces. Pointwise physical U_D equality can be a small tile-switch/list lemma. Do not assert equality of chronological prefix partitions or mixed-family commutation.

Optional count corollary: q=1+|D|−2j_D follows from the archived ±1 law at D prefixes and intact non-γ classes. Its aggregate join count is order independent because q is. This needs finite cardinality packaging but no STAR or topology. It is separate from an abstract chord-noncrossing equivalence, whose cyclic predicate/proof remains an unimplemented review item, and from the geometric same-side chord theorem.

Controls: shared-old singleton gives two pieces, including fixed intervals with parallel S/R edges; C1 D empty gives the chosen old γ cycle as one piece. The T*=toggle(c1Old,X) two-self-site control must give one piece after two D switches, while naive unreconnected cuts give four runs. It can be certified later by archived matching/termination transport and the existing C1 factor tables; no new extraction on D is permitted.

Review gate G2: closure proven in both directions, restriction independently bijective, full quotient cannot mix γ and non-γ labels, order transport exact. Stop if this needs a stronger hypothesis or a representative-dependent orientation.

## 5. Checkpoint 3 — Companion sites and forward rotation

```text
companionOf (x : SingleSite γ) : Companion γ
CompanionSite (K : Companion γ) := {x : SingleSite γ // companionOf x = K}
companion_site_nonempty (star : Star γ) (K : Companion γ) :
  ∃ x : CompanionSite K, True
gammaIncoming (x : SingleSite γ) : GammaInterval γ
gammaOutgoing (x : SingleSite γ) : GammaInterval γ
single_site_successor (x : SingleSite γ) :
  (gammaRestriction γ).toFun (gammaIncoming x) = gammaOutgoing x
single_site_flanks_same_piece (x : SingleSite γ) :
  pieceOf (gammaIncoming x) = pieceOf (gammaOutgoing x)
sitePiece (x : SingleSite γ) := pieceOf (gammaIncoming x)

CompanionVisit (K : Companion γ) := {v : OldVisit F // ownerOldVisit v = K.val}
companionVisitRotation (K : Companion γ) :
  Bijection (CompanionVisit K) (CompanionVisit K)
  -- forward value e(out(v)); inverse oldStartVisit(in(v))
companionVisitSiteBijection (star : Star γ) (K : Companion γ) :
  Bijection (CompanionVisit K) (CompanionSite K)
companionSiteRotation (star : Star γ) (K : Companion γ) :
  Bijection (CompanionSite K) (CompanionSite K)

companion_attachment_routing (star : Star γ) (K : Companion γ)
  (x : CompanionSite K) :
  π final (gammaIncoming x).val = outgoingOld (companionVisit x) ∧
  π final (outgoingOld (companionVisit x)) =
    (gammaOutgoing ((companionSiteRotation star K).toFun x)).val
```

Here `final := F.switchConfiguration T`, `gammaIncoming x` uses x's canonical γ visit, and `companionVisit x` uses its opposite old entry. The inverse site map sends an old K visit to its physical cell and derives the Single/companion proof from STAR. It is not a component representative choice. Site rotation is **conjugated old forward visit rotation**; no arbitrary integer indexing.

Prove one native orbit of the companion visit rotation by its incoming-label conjugacy to π_T on the owner fibre. This requires a small finite/quotient proof, not a planar curve-order axiom. Prove the actual attachment equation from `final_visit_routing` and independently defined in/out inverse identities. Keep `non_gamma_flanks_gamma` as a reusable local theorem with opposite-visit ownership hypotheses at both endpoint sites; STAR is a corollary, not its necessary input.

Use the corrected paper argument for same-piece incidence: D end factors fix the **incoming** γ label at a Single site. Do not translate referee4 blind P4(c)'s stronger literal sentence into a lemma that also fixes its outgoing label. The latter can end at a Self site and be moved; specification §9.5 supplies a physical finite counterexample. No stronger hypothesis is necessary for the actual same-piece conclusion.

Controls: one-site rotation fixed; C1 companion visits/site rotation X↔Y; adjacent I₃ empty is retained with distinct endpoint sites and actual flanks; singleton Self has no companions and its two actual arcs remain distinct. Certify the proposed six-label, three-site direction control if this checkpoint is authorised to include new physical certificates. The specification gives its twelve first returns, explicit global tile changes and old/final tables. Ordinary kernel `decide` is permitted for physical finite tables; derive termination and geometrically extracted S afterwards. A supplied expected matching is not an extraction proof. This is the first control that distinguishes σ_K from σ_K⁻¹.

The companion-interval/two-piece control in specification §9.5 uses the same off-F matching with two additional old F toggles. It verifies that a companion interval's left and right Γ flanks can lie in different pieces, although the in/out Γ pair at each site lies in one piece. Kernel certification can reuse that matching after proving transport. It is a useful independent guard against applying the same-piece lemma to the wrong two flanks.

Review gate G3: same-piece incidence is a theorem at one site, and is not mistakenly claimed for both endpoints of every K interval. Rotation acts on visits/sites. No quotient of it to piece labels is assumed; repeated sites/identical piece incidences are retained.

## 6. Checkpoint 4 — Hypergraph incidence and component reduction

```text
PieceVertex γ := GammaPiece γ
CompanionEdge γ := Companion γ
CompanionDart γ := Sigma (fun K : Companion γ => CompanionSite K)
pieceVertexOf (d : CompanionDart γ) := sitePiece d.2.val
companionEdgeOf (d : CompanionDart γ) := d.1
PieceIncidence P K := ∃ x : CompanionSite K, sitePiece x.val = P
PieceAdjacent P Q := ∃ K, ∃ x y : CompanionSite K,
  sitePiece x.val = P ∧ sitePiece y.val = Q
PieceConnected := reflexive finite-walk closure of PieceAdjacent
PieceComponent := Quotient of its proved setoid

singleSelection (T F h γ) : SiteSelection F
single_selection_mem (x : F.CellIn) :
  x ∈ (singleSelection γ).sites ↔ SinglePredicate γ x
pieceSiteComponentBijection (star : Star γ) :
  Bijection
    (InteractionComponent T F h (selfConfiguration γ) (singleSelection γ))
    (PieceComponent γ)
```

The new walk relation mentions site witnesses and old companion identities, not the final native relation. The underlying bipartite graph has vertices `Sum (GammaPiece γ) (Companion γ)` and edges the selected **physical cells**. Prove its endpoint identification using the full intermediate vertex decomposition and the site-piece theorem. Distinct companion IDs and distinct site IDs must survive this identification, even if logical incidence supports agree.

Prove the piece-to-piece walk equivalence by expanding/contracting two-edge P–K–Q paths. Prove every base component contains a piece using nonempty companion site fibres under STAR. The induced inclusion on component quotients is bijective; a canonical inverse can use the uniquely determined component, with classical existence justified. Do not choose a particular neighbouring piece to define a purported vertex morphism.

Full STAR plus **all** remaining Single sites is the exact hypothesis for this component bijection. Without STAR, or with an arbitrary sub-selection, unattached companion vertices may be omitted. Do not silently strengthen the theorem to arbitrary selections. A future sub-selection variant would have to retain isolated companion components or restrict to attached companions and state a separate carrier theorem.

Controls: isolated Self-only pieces retained; singleton Single unary companion edge; adjacent two distinct companion hyperedges with identical singleton support; C1 one companion edge with two separate darts, two parallel edges in the bipartite graph, one component. General H_site loops and H_route parallel edges remain covered by accepted tests. A Self site must not be reinserted as an attachment edge linking its post-D pieces.

Specification §9.5 additionally supplies a non-unary hyperedge on two different pieces, with incidence graph P₀–K–P₁ and one final six-cycle. It exercises path contraction beyond unary/repeated-piece edges. Its current status is `finite calculation`/`paper proof`, not a new kernel result.

Review gate G4: independently defined incidence paths agree with H_site(U_D,A), no old-base/full-selection graph is substituted, and every omitted/unattached case is explicit. Stop on a failed witness-surjectivity or type-decomposition argument.

## 7. Checkpoint 5 — Transfer locality and physical curves

First prove, from STAR's disjoint/exhaustive partition of F and tile involutivity:

```text
full_after_self_and_single (star : Star γ) :
  selectedConfiguration (selfConfiguration γ) (singleSelection γ)
    = F.switchConfiguration T
```

Then compose, rather than redo, D5b.3:

```text
finalToPieceComponent (star : Star γ) : O final → PieceComponent γ
final_to_piece_component_surjective (star : Star γ) (κ : PieceComponent γ) :
  ∃ O : O final, finalToPieceComponent star O = κ
pieceBlock (star : Star γ) (J : I) : PieceComponent γ
PieceFibre (star : Star γ) (κ : PieceComponent γ) :=
  {J : I // pieceBlock star J = κ}
pieceRestriction (star : Star γ) (κ : PieceComponent γ) :
  Bijection (PieceFibre star κ) (PieceFibre star κ)
pieceOrbitDecomposition (star : Star γ) :
  Bijection (O final)
    (Sigma (fun κ => native orbit quotient of pieceRestriction star κ))
```

The fibre and native quotient may transport the existing `InteractionFibre`, `interactionRestriction`, `RestrictedOrbitClass` and `InteractionOrbitSum` along the proved component and configuration bijections. Prefer this to duplicating restricted-power and dependent-sum proofs. Expose representative equations and both inverse identities. The surrogate “one orbit per block” is forbidden.

Actual affected final curves use the archived `currentIntervalOrbitReconstructionBijection` with derived outside-F agreement. Add the physical component map/surjection only by composition. An isolated piece has one final orbit/curve because no remaining factor moves it; prove this as a separate special case, not a graph-connectedness rule. Do not introduce a unique post-surgery Γ or an origin/Born° population label.

Compulsory control: prove the **marked** C1 STAR instance, then reproduce one H_piece component with two actual final affected curves. Existing C1 first returns/S/tables/physical counts are already kernel verified; the new marked hypergraph reading is not. Explicitly refute injectivity of the final-to-piece-component map. Shared-old singleton must retain two distinct arcs/curves through one cell in different piece components.

Review gate G5: all N8–N10 interfaces hold under the specified h/γ/STAR without topology or dynamics, all controls pass, and the new kernel audit preserves all accepted records. Stop for milestone review before optional expansion or D5b.5.

## 8. Optional checkpoint — Γ slot rotation and compression

Authorise separately if useful after the core mathematical review:

```text
companionSlotRotation (star : Star γ) (K : Companion γ) :
  Bijection (GammaInterval γ) (GammaInterval γ)
  -- a_x ↦ a_(σ_K x), identity outside those incoming slots
gammaReturnPermutation (star : Star γ) :
  Bijection (GammaInterval γ) (GammaInterval γ)
  -- first positive final return, after one or two steps
gamma_return_rotation_factorisation (star : Star γ) :
  gammaReturnPermutation star = gammaRestriction γ composed with product of slot rotations
gammaReturnOrbitBijection (star : Star γ) :
  Bijection (native quotient of gammaReturnPermutation star) (O final)
```

Prove the slot subset injection from entry ends, complement preservation, inverse σ_K, disjoint supports for distinct companions, and finite enumeration/order independence of the product. For Ψ use final flanks to prove no consecutive non-γ labels; define and verify its backward first-return inverse. For orbit correspondence expand a compressed step to one/two full steps and compress a full path, ensuring every final orbit meets γ. Do not postulate a first-return termination field or define compressed orbits to be final classes.

This is genuinely new finite proof work of moderate difficulty. It has a paper proof in the specification, but no kernel result now. Controls: C1 Ψ=id on two Γ labels, three-site Ψ=id on three labels with σ-inverse mutation failing, adjacent Ψ=(0 3), and Self-only Ψ=π_D. This optional theorem is about a permutation **within** the blocks, not a bijection of final curves with hypergraph components.

## 9. Difficulty, risks and no-go statements

| Task | Mathematical / formal difficulty | Principal risk and required response |
|---|---|---|
| Mark/actual-arc ownership and STAR | Low / low–moderate | Confuse actual arcs with curves or cells; require the physical-owner equation and two-arc exhaustiveness. |
| D filter and configuration bridge | Low / moderate | Quotient equality decidability, list membership and subtype transports; use classical reasoning and canonical F enumeration. |
| γ restriction and full vertex sum | Low–moderate / moderate | Define an intersecting orbit before excluding unrelated labels; prove forward and inverse preservation first. |
| Same-piece Single-site flanks | Low / low–moderate | Wrong support location or outgoing endpoint convention; use actual entry-end support and independently defined old exits. |
| Companion old/site rotation | Low–moderate / moderate | Missing extra F-visits or wrong direction; STAR makes all K visits Single; test three sites. |
| Bipartite component bijection | Moderate / moderate–high | Lose repeated sites, isolated vertices or unattached companions; retain darts and exact STAR/full-selection hypothesis. |
| Final decomposition transport | Low mathematically / moderate dependent typing | Different configuration/quotient types; prove equality and transport existing restricted native quotient and Sigma maps explicitly. |
| Optional first-return/slot factorisation | Moderate / moderate–high | Circular orbit definition or off-by-one site rotation; define maps physically and prove inverse/step expansion. |
| Topology / LLRR selection / boxes | Separate programmes | No core assumption is inserted to cover these missing interfaces. |

**Do not authorise these formulations without a separate corrected statement:**

- H_piece connected component = one final curve: **false**, including explicit STAR C1.
- Every old Self site is a split, or pieces are unreconnected cut runs: **false**, two-self-site physical variant.
- All companion intervals survive in one final curve: **false** in C1; retention requires actual membership evidence.
- A permutation on Γ piece labels induced by companion rotation: **unresolved formulation**; repeated incoming slots may map to different pieces. Use site/slot carriers.
- All-prefix invariance of D-first piece blocks: **false**, shared-old singleton. Existing general old-base H_site provides the correct all-prefix theorem.
- Partition of cell coordinates or geometric support by attachment blocks: **false**, distinct arcs can share a cell.
- STAR inferred from h or observed laps: **false/unsupported**. LLRR selection, parity eligibility and designated Γ interpretation require a dynamical bridge.
- Same-side chord theorem without an embedding/side package: **unresolved topology interface**. It is unnecessary for canonical pieces or attachment locality.
- Attachment implies box enlargement, inclusive diameter growth or bin promotion: **unsupported/false as a structural inference**; belongs to D5b.5 with actual geometry and threshold hypotheses.

New controls remain labelled `finite calculation` or `paper proof` until the kernel has accepted their proofs. Do not change historical evidence labels retroactively. Future mathematical discrepancies must stop the implementation for review rather than be hidden by stronger hypotheses, coarser identity types or an axiom field.

## 10. Future audit and preservation strategy

Future authorisation must cover new modules, example sources, report and a **new versioned verifier**, plus exact aggregate import/wrapper updates. The current verifier has a seven-module whitelist; changing it now would violate this specification-only task. Prefer `scripts/phase3/verify_D5b4.py`, preserving `verify_D5b1.py`, `verify_D5b2.py`, `verify_D5b3.py`, all their evidence and the archived Phase II/A–C2 verifiers. Record the exact authorised changes to `Phase3/All.lean` and `scripts/verify_phase3.sh` before implementation. Do not assume authority to make those changes from this plan.

At every implementation checkpoint:

1. Compile the substantial new theorem module, its example module and aggregate; run the root build as required by AGENTS.md.
2. Enumerate source declarations and capture exact kernel-printed names/kinds/types, including every generated constant after importing the aggregate.
3. Audit every transitive kernel foundation and reject custom axioms/unproved assumptions; scan nested sources and probes for forbidden proof escapes. Ordinary `decide`, classical reasoning and noncomputable definitions remain permitted.
4. Compare **all existing entries individually**: original 738 signatures/1,552 records; complete frozen non-Phase-III projection of 2,114 records; Phase III 297 named/195 theorem types and 401 named/generated records, including generated exact types. Every added declaration must remain in the authorised Phase III namespace.
5. Run the accepted archived read-only audit independently into fresh output. Do not use historical writer wrappers or overwrite old inventories.
6. Verify accepted file hashes, both immutable tag objects/targets, branch/HEAD/index and tracked/staged diffs. Explicitly whitelist new files and any approved aggregate/wrapper transformations. Run addition-equivalent Git whitespace checks without staging.
7. Retain distinct checkpoint outputs, physical certificates and failure diagnostics. Exact inventories are reproducible; timing/build logs are run-specific. Preserve the original accepted D5b.3 evidence unchanged.

Beware lazy equation lemmas generated in archived namespaces by unfolding old definitions: D5b.3 already documented this issue. Compare the complete namespace projection, rather than accepting a harmless-foundation new constant in an old namespace. Avoid changing old source or frozen inventories to accommodate it.

Physical controls must derive h and the extracted S from actual first returns or archived matching transport. Finite successor-table premises must be discharged for an actual global configuration. No expected matching, supplied orbit assignment, assumed block count or retrospective certificate replacement is acceptable.

No commit, tag, push or D5b.5 is included in any proposed checkpoint without separate authorisation. Both reference trees remain strictly read-only, including Git metadata, caches and hidden files; every generated file stays inside this project.

## 11. Completed D5b.4a checks and review decision

The fresh current verifier ran non-overwriting into `.lake/phase3_D5b3/D5b4a_preflight_audit` and passed all 18 commands plus the independent archived 59 commands. Root and aggregate builds, exact types/generated constants, kernel dependencies and proof/axiom scans pass. Combined records remain **2,515**, with 297 Phase III named declarations/195 theorems and 401 Phase III records. Original 738 signatures/1,552 records and the Phase II 2,114-record projection remain byte-identical; selected complete current inventories were additionally compared byte-for-byte with accepted outputs. No external package exists and D5b.4a adds zero Lean declarations.

All 1,247 existing non-ignored files were frozen before analysis; final checks recompare them, all 871 archived blobs, six read-only reference hashes, immutable v1/v2 tags, index, branch/HEAD and tracked/staged diffs. Only the two requested Markdown files are new non-ignored files, and their Git whitespace checks pass. The specification records the exact tag objects/targets and index hash. Fresh calculation/verification/completion output is ignored under `.lake/`; all previous evidence remains unchanged.

The mathematical review can approve core G1–G5 with explicit γ/STAR and the restricted-piece/bipartite-component definitions. There is no need to resolve LLRR marking selection or planar chord topology to implement that conditional finite library. Decide separately whether to include the optional slot/first-return theorem and kernel-certify the new three-site and two-self-site controls. The false stronger statements above are no-go targets, not remaining proof obligations.

**Mandatory stop:** return these two documents for mathematical review. No Lean source, previous report, verifier or historical evidence was changed; no staging, commit, tag, merge, rebase or push occurred. D5b.4b and D5b.5 have not begun.
