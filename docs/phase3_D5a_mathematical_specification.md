# D5a — Companion attachments and interval hypergraphs: mathematical specification

2026-10-13. **Specification and feasibility review only.** No new Lean declaration is claimed verified. Proposed results below have paper arguments or explicitly labelled finite calculations; the existing kernel results are identified separately. D5b needs its own authorisation.

## 1. Review outcome and scope

There are two useful, different connectivity objects:

1. An **actual routing incidence graph** on the fixed surviving intervals. Its components should correspond exactly to native current-permutation orbits, hence to actual affected curves under the existing hypotheses.
2. An **attachment interaction hypergraph** on self-surgery pieces, with companions as hyperedges. Its components contain unions of final native orbits. They provide invariant subproblems, generally with several reconstructed curves per block.

The manuscript's corrected §12gm P4 supports the second interpretation. It does not establish one curve per attachment block. A finite four-interval calculation below, realised by an explicitly traced Truchet configuration, has one attachment block and two final curves. Thus an attachment-hypergraph/component bijection with final curves is false in general. The correct target is a surjection from final orbit classes onto attachment blocks, together with restriction/decomposition within each block.

Cell-coordinate contact is a third, coarser relation and does not model curve connectivity. The frozen library already verifies two different reconstructed curves through one physical cell. Keep arc identities, entry-side visits, interval identities and cell support as separate types.

A reusable general Truchet development can proceed without LLRR dynamics. The manuscript-specific companion model additionally needs a distinguished old affected component Γ and the explicit hypothesis that every exchanged cell has at least one old arc on Γ. Neither datum is supplied by termination or by an unmarked interval permutation. No extra termination assumption is needed. No origin, Lost/Born°, population, parity-selection, probability or scaling interface is developed here.

## 2. Sources, corrected conventions and frozen interfaces

All reference files were read, never executed or modified. Exact reference paths:

| Reference | Passage and relevance |
|---|---|
| `/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md` | Corrected §12gj v2, lines 17613–17712: half-edge skeleton, S1/S1′ support reconstruction, S4 visits, S5′ whole retention. |
| Same file | §12gm body with v2 annotations: §0/P1/P2, 17841–17880; P3, 17882–17898; P4, 17900–17921; P5, 17923–17937; interval answer, 17939–17951. |
| Same file | §12gn, 17953–17975: full-F intermediate convention, shared-cell correction, threshold correction, companion/hypergraph referee conclusions. This is the end of the inspected manuscript; there is no later D5 section there. |
| Same file | §12gg §0, 17373–17381 and §6, 17506–17528: Γ/lap participation and attachment selection depend on additional dynamics. §12gl, beginning 17734: exact decomposition request and empirical boundary. |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_blind_derivation_2026-10-11.md` | P3, 209–249; P4, 255–295: same-piece flanks and invariant blocks; P5, 346–388: three consecutive intervals and inclusive-diameter threshold. |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_report_2026-10-11.md` | §2.2 full-F correction; §2.4, 155–178 shared cells; §2.5, 180–206 header/bin correction; §§3.1–3.3, 211–250 unified routing, 2M labels and same-piece flanks; §4 chord counterexamples. |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_report_2026-10-11.md` | Corrected half-edge/empty-segment convention and S3 legal constructions. |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_blind_derivation_2026-10-11.md` | S3, 194–213, geometric information loss; its earlier midpoint carrier and S4 count are superseded, not adopted. |
| `/Users/liamwelsh/Claude/vant-hunts/THEOREM.md` | Step 2 physical two-tile and entry/exit conventions. |

The six required local closure/D4 documents were consulted: `phase2_closure_manuscript_correspondence.md`, `phase2_closure_reconciliation_issues.md`, `phase2_formal_theorem_catalogue.md`, `phase2_initial_closure_report.md`, and the D4 specification and plan. C28–C31 and R1–R8 identify the remaining interfaces. Their earlier preparation-time Git/blocker descriptions remain historical; the current baseline is the completed v2 archive and its release integrity note.

Competing/superseded formulations remain visible: headings labelled “version 1” with corrected v2 bodies; referee3's midpoint model; P4's literal full-Q “orbits”; the loose P5 header and S5′ phrase equating box extension with bin growth; the referee4 blind P2 local-arrow typo. Use native 2M interval orbits below. No manuscript correction is applied during D5a.

Relevant frozen declarations, all in namespace `TurmiteLean` or `TurmiteLean.Phase2`:

| Frozen interface | Exact hypotheses and use |
|---|---|
| `intervalEntryBijection`, `intervalStartBijection`, `interval_exactly_one_entry_exit` in `Phase2/EntryPorts.lean` | T,F,h; canonical S-edge endpoints and 2M cardinality, including M=0. |
| `currentSegmentPermutation`, `current_successor_formula`, `current_successor_start` in `Phase2/CurrentPermutation.lean` | T,F,h,U; permutation algebra for arbitrary U. Entry direction S∘R_U; exit direction R_U∘S. |
| `physical_local_routing` in `Phase2/SegmentPermutation.lean` | T,F,h, two distinct entries at one cell and their actual old R_T partners; full-F complementary routing. |
| `current_switch_right`, `current_switch_left`, `current_switch_left_factor_static` | T,F,h,U,x∈F; π_toggle=π_U τ_end=λ_start π_U and λ_start=π_U τ_end π_U⁻¹. |
| `interval_end_switch_two_labels`, `interval_end_switch_commute`, `end_supports_disjoint`, `end_product_perm` | Exactly two end labels; disjoint support at different cells; order independence in the fixed family. |
| `CurrentIntervalOrbit`, `currentIntervalOrbitClass`, `current_interval_orbit_iff_connected` in `Phase2/SwitchCompatibility.lean` | T,F,h,U; native common-forward-iterate quotient, independent of geometry. |
| `currentIntervalOrbitReconstructionBijection`, `current_interval_orbit_iff_curve` | Additionally `AgreeOutside T U F`; actual affected U-curves, all meeting the full F. |
| `current_split_iff_interval_orbit`, `current_switch_cycle_count` | Additionally outside agreement and x∈F; same-current-orbit split versus distinct-orbit join, native ±1. |
| `Configuration.arc_eq_iff`, `arcCell_arc`, `arcCurve_arc` in `ExchangedArcGeometry.lean` | Actual internal arc quotient. Equal cells do not imply equal arcs. |
| `interval_box_exact`, `interval_empty_box` in `Phase2/IntervalGeometry.lean` | T,F,h; finite raw support off F; empty support has optional box none. |
| `orbit_support_intervals`, `orbit_support_reconstruction`, `orbit_exchanged_support_entry` | Final full-switch quotient; raw interval support plus the orbit's own exchanged-cell contributions. |
| `orbit_box_exact`, `orbit_box_curveBox` in `Phase2/IntervalBoundingBox.lean` | Final full-switch exact integer cell-coordinate boxes. No existing arbitrary-current box theorem is inferred. |
| `BoundingBox.exact_hull`, `hull_below`, `point_below`, `exact_unique` | Existing finite support/hull calculus; no diameter/bin API. |

Exact selected kernel-printed types are appended below. The complete preserved inventories remain authoritative for other imported names.

## 3. Fixed carriers and equality conventions

Fix arbitrary `T : Configuration`, finite duplicate-free `F : ExchangedCells`, and `h : SegmentExtraction.Terminates T F`. Write

- P=F.Port, S=`SegmentExtraction.matching T F h`;
- E=`EntryPort F`, X=`ExitPort F`;
- I=`Interval T F h`=S.Edge, an unoriented edge quotient;
- e:I→E=`intervalEnd T F h`, s:I→X=`intervalStart T F h`;
- j:E→I=`intervalOfEntry T F h`, the inverse of e;
- R_U=`SequentialRepairing.localMatching U F`;
- π_U=`currentSegmentPermutation T F h U`.toFun.

Entry flags use `TruchetOrientation.isEntry (F.global p)`: N/S in even cells and E/W in odd cells. e is the **entry end**; s is the **exit start**. Every interval, including an empty one, has two distinct ports. Its endpoints can be in different exchanged cells. No individual curve orientation or representative is chosen.

π_U(I)=S.edge(R_U(e(I))). On entries this is S∘R_U. On exit starts forward traversal is R_U∘S, the inverse of the full-port product. Do not descend the full product through arbitrary S-edge representatives.

Native current equivalence is I~_U J iff ∃m,n∈Nat, π_U^m(I)=π_U^n(J). Its quotient is `CurrentIntervalOrbitClass T F h U`. The carrier I is fixed; the quotient partition depends on U. The final D3 quotient `IntervalOrbitClass T F h` is used only at U=F.switchConfiguration T, with the existing final-specialisation bridge.

Equality is deliberately typed:

| Type | Equality means |
|---|---|
| Port | Same exchanged cell and same side; subtype proof fields do not create extra identities. |
| Physical local arc in U | Equality in `U.Arc`, i.e. same paired half-edges under U.internal; the two arcs at a cell remain distinct. |
| Interval | Equality of S-edges; changing raw support or boxes is not its identity convention. |
| Native orbit class | Equality in the quotient for the specified U. Classes in different U quotients are not silently identified. |
| Site visit | The particular entry half-edge at an F-cell, naming an old arc, not just its cell. |
| Cell support | A projection of actual arc/interval data; several arcs or curves can project to one cell. |

A geometric visit can use either arc at a cell, so a curve can have two different visits there. Repeating the same directed arc after a full period is a repeated traversal event, not another physical arc. If dynamical event multiplicity is later required, add an occurrence index and the walker data; F's finite set and E do not encode that history.

## 4. Canonical visits, flanks and local companions

Use V=E as the old visit carrier. Define **independently of the final successor**:

- α_T(v)=T.arc(F.global v.val), the actual old arc;
- op(v)=`oppositeEntry F v`, the other entry at the same cell;
- in(v)=j(v), the interval ending at that entry;
- out(v)=s⁻¹(r_T(v)), where r_T:E→X is the physical old internal pairing (`currentPairingBijection T F`).

out(v) is the interval starting at the old arc's exit. It is not defined as a desired flanking neighbour. The frozen successor formula then gives the paper identity π_T(in(v))=out(v).

For J∈I, its old ending visit is v_e(J)=e(J). Its old starting visit is v_s(J)=r_T⁻¹(s(J)); this is the entry of the old arc feeding J. It is generally different from e(J). Define

L(J)=in(op(v_s(J))),  R(J)=out(op(v_e(J))).

Complementary tile routing yields, at the final full exchange:

**(F1)** π_final(L(J))=J and π_final(J)=R(J).

Proof: J=out(v_s(J)); the new arc from the other entry at that starting site feeds J. At the ending site the new arc from e(J) feeds the interval formerly fed by the other old arc. These are the two instances of `physical_local_routing`. Bijection gives the predecessor identity. No Γ/companion labels or planar topology are needed. L,J,R may coincide in fixed-point cases.

The map v↦α_T(v) should be a canonical bijection onto the actual old arcs in F. Injectivity follows from `arc_eq_iff`: different entries cannot be internal mates because internal pairing reverses the flag. Surjectivity chooses the entry endpoint of each internal arc using that same flip, not a component orientation. The prospective local-arc companion map transports op through this bijection. It is fixed-point-free and involutive on **local arcs in F**.

A **companion curve** is different: the other arc's old component is a site-indexed value. It can equal the first arc's component, and one curve can meet several other curves at different cells. This is not a canonical global involution on curve components.

Configuration tags are essential. α_T(v), α_U(v), α_toggle(U,x)(v) use the same entry label but different actual paired sides and different arc types. Old ownership stays as a decoration of fixed intervals; current ownership is the U-native class; a distinguished current Γ would need an additional selected component/marked traversal. It cannot be transported as a unique identity through arbitrary splits.

## 5. The extra Γ datum and the manuscript's site model

Let O₀=`CurrentIntervalOrbitClass T F h T`, and owner₀(I)=class_T(I). It identifies actual old affected curves via the frozen current reconstruction theorem with the tautological outside agreement T=T.

For the manuscript-specific branch, supply γ∈O₀ and explicitly require

**(STAR)** for every x∈F, at least one of the two old entry visits at x has owner γ.

This is a modelling hypothesis for an arbitrary finite Truchet frame. It is not implied by h. A real LLRR lap would need a separate dynamical bridge establishing it and identifying γ; that bridge is outside D5a/D5b's initial scope. γ itself already entails a nonempty represented carrier. For F=∅ use the general constructions, not a phantom Γ vertex.

Define D as the cells whose **two** old entries have owner γ. A singly attached site is a cell whose exactly one old entry has owner γ; the other has a unique K≠γ. Companions are the represented old classes K≠γ. STAR partitions F into D and singly attached sites. Every such K has at least one site: an interval representing K has an entry in F, where STAR forces the other old entry to be Γ's. Sites of different companions are disjoint cell sets; one companion can have several sites.

A site record stores x, its Γ entry, its K entry, the two actual old arcs, the companion class, and each visit's in/out intervals. The cell alone cannot tell which old arc is the Γ arc. A minimal incidence identifier is `(x, entry-side)`; the supplied type E already provides it. Keep actual arc identities for physical statements and preserve both flanks even if their interval labels happen to coincide.

What is derivable and what is missing:

- Full T,F,h determine S, all local arcs, old and current native partitions and raw interval geometry. Given γ, local companion/site classification is derivable.
- The cell-labelled unmarked skeleton can recover R_old as the other Truchet pairing and hence the old partition. It still does not identify the physically intended Γ. Choosing a lexicographically first class would not establish a walker/origin interpretation.
- π_final alone has no site/arc roles, old partition or geometry. Even (P,S,R_old,R_final) with fixed cell-side labels loses the interior geometry; the concrete same-matching example in §10 changes boxes.
- S plus boxes loses individual interior arc visits. If attachment is meant at sites outside F, retain the full extracted arc trace or a refined arc-incidence decoration. Boxes cannot answer that question.
- Symbol parity, lap eligibility, and whether a contact is actually selected for exchange require extra state/traversal information. A static contact relation is not the LLRR exchange rule.

## 6. Three hypergraph formulations

### H_route: physical routing on intervals — exact current curve connectivity

Vertices are I. Hyperedges are the actual local R_U edges, `(localMatching U F).Edge`. Darts are P, with vertex map p↦S.edge(p) and edge map p↦R_U.edge(p). Incidence means a dart has those two labels; it is not defined by native orbit membership.

Every R_U edge has two distinct ports. Their interval labels may coincide, giving a loop. Distinct R edges remain distinct even if they have the same interval endpoints. Keep the darts and entry/exit roles, including repeated incidences at one vertex. Isolated vertices are included in the carrier; physical total pairing supplies at least one incident edge to every interval, so none disappear. F=∅ gives empty vertices and edges.

Connectivity is an independently defined finite alternating vertex/hyperedge walk (reflexive, with either direction allowed). Each hyperedge links an interval A to π_U(A), taking its unique entry dart as the source. Conversely every successor step is represented by that physical edge. Therefore:

**(H1)** Connected_route(I,J) iff `CurrentIntervalOrbit T F h U I J`.

Paper proof: generator edges imply native equivalence by the successor formula; conversely common forward iterates give two paths to a common vertex. Transitivity completes both directions. This leaves a real finite-incidence proof obligation, not an encoded orbit definition. Component quotients should be bijective. Compose with `currentIntervalOrbitReconstructionBijection` for actual curves, requiring exactly h and `AgreeOutside T U F`.

Untyped unordered incidence alone loses traversal direction (a cycle and its inverse have the same undirected graph), local port names and geometry. Retaining typed darts and raw boxes recovers the needed routing/decorations. H_route is a useful general interface, but is not the P4 companion hypergraph.

### H_site: interaction of base orbits through selected local factors — invariant blocks

Choose U₀ and a duplicate-free selected subset A⊆F. Let π₀=π_U₀. Vertices are its native orbit classes. Hyperedges are selected cells x; each has two labelled incidence darts, the classes of the two end intervals A_x,B_x at x. Equal class endpoints give a loop; repeated connections at different cells remain distinct edges. Every base orbit is retained, including isolated ones and fixed intervals. Connectivity is a finite incidence walk.

For each component κ, Bκ is the set of all intervals whose base class is in κ. π₀ preserves Bκ, and every selected τ_x does too: its two moved labels belong to the same κ. Their inverses do likewise. Consequently the permutation after the selected physical toggles preserves Bκ.

**(H2)** Every final native orbit is contained in exactly one Bκ.

**(H3)** The resulting map final-native-classes→H_site-components is surjective. Every base component contains a represented interval; that interval's final orbit maps to it. Restriction of the final bijection and its inverse to each Bκ is a bijection. Thus final orbit classes decompose as the disjoint union of orbit classes of these restricted permutations.

**(H4)** These are the **finest common invariant blocks of π₀ and all selected factors individually**, equivalently the least equivalence relation generated by base-orbit equivalence and the factor endpoint pairs. Invariance means each block is fixed setwise: for every interval J, J and π₀(J) lie in one block, and J and τ_x(J) do too. Merely permuting the blocks, or preserving an equivalence relation as an automorphism, is weaker and is not the hypothesis. Any such blockwise invariant partition must put each generated path in one block. Do not call this the coarsest common invariant partition: the one-block partition is always a coarser one.

Native final connectivity is finer than this interaction connectivity and can be strictly finer. H_site loses cyclic ordering within base orbits, factor endpoint positions if only class incidence is retained, and all boxes. It cannot reconstruct the final permutation or its cycle count without those decorations. This general formulation needs no Γ or STAR; physical current-curve interpretation again needs the existing outside agreement.

### H_piece: the manuscript's companions on Γ self-surgery pieces

Assume STAR and fix old γ. Define U_D by toggling exactly D in T, but retain the **full-F interval carrier**. Let π_D=π_U_D. D factors move only intervals owned by γ. They leave each old companion's entire rotation unchanged. The Γ pieces are π_D-native classes containing γ-owned intervals; preservation of the γ subset proves every interval in such a class is γ-owned. Do not use two full-Q classes as two pieces.

At a singly attached site v, neither its Γ incoming end label nor its cell is a D-factor support. Hence π_D(in(v_Γ))=π_T(in(v_Γ))=out(v_Γ). The two flanks therefore lie in one piece, even if empty or equal. This is a short paper consequence of factor locality, not an assumption in the definition.

H_piece vertices are these pieces. Its hyperedges are old companion classes K. Incidence darts are the different sites of K, mapping to the piece of the Γ incoming flank. The site record also retains the outgoing flank; the proved same-piece lemma shows both give the same incidence. Different sites on one piece yield repeated incidences; different companions incident to the same pieces remain different hyperedges. A one-piece companion is a unary edge, not discarded. Isolated pieces are retained. Companions here have nonempty site sets; a component avoiding F is not an attachment hyperedge in the fixed carrier.

H_site with base U_D and remaining sites F∖D is a bipartite multigraph on Γ pieces plus intact companions. Eliminating the companion vertices gives H_piece. Because every companion has a site, their component quotients should be canonically bijective. The blocks contain each piece's intervals and every incident companion's intervals. H2–H4 transfer; the final-orbit map onto H_piece components is a **surjection**, generally not injective.

This is the corrected reading of P4. Blocks partition interval and half-edge identities, and hence actual **new arc identities**. They do not partition F-cell coordinates or integer support: different blocks can traverse different arcs at the same exchanged cell. Hyperedges alone cannot reconstruct cyclic words, individual boxes or E_k. Count additivity is over independently reconstructed curves inside disjoint identity blocks. No population/origin correction is attempted.

## 7. Exact locality hypotheses and order dependence

For general H_site, require a finite carrier, a base bijection and independently defined two-label transpositions (the physical instantiation supplies these), together with the selected list's exact support data. For the physical frame the only geometric input remains T,F,h; current actual-curve interpretation requires outside agreement. No planar embedding or LLRR hypothesis enters H2–H4.

For H_piece require the explicit γ and STAR data, D defined from **old** ownership, the full-F U_D successor, and all remaining selected factors from the same fixed end-label family. Same-family commutation and duplicate-free product results supply order independence. The two composition sides must stay separate:

π_toggle(U,x)=π_U∘τ_x^end=λ_x^start∘π_U,

where λ=π_U τ π_U⁻¹ is factor conjugacy, not conjugacy of the successor update. Mixed-family commutation is false in the verified adjacent example.

**Important restriction:** H_piece blocks are invariant for U_D and for any subsequent subset of the remaining sites. They need not be invariant for earlier or arbitrarily interleaved stages in which some D cells have not yet been toggled. Commutation allows D-first reordering as a proof device for the final permutation; it does not make the actual intermediate orbit partitions or operation types identical.

A frozen counterexample is `SwitchExamples.singleton_shared_before/after`: the old successor swaps its two interval labels, the final successor fixes both. Take γ to be the one old class and D=F=single. H_piece after D has two isolated pieces, but the old successor crosses those blocks. Thus “the final attachment blocks are preserved at every chronological stage” is false. General interaction blocks built instead from the old permutation and all factors are preserved throughout, but under STAR they often collapse all Γ pieces into one block.

Likewise, a site that is an old Γ/K contact can later act as a split of an already joined current curve. The two-site example has one join and one split in either order. A current same-orbit test is verified; old “companion” nomenclature does not force every site operation to be a join. Flanking equations at an intermediate U require the two endpoint site tiles already be switched relative to T; they are not an arbitrary-U statement.

## 8. Geometric consequences and limits

For a final orbit O containing J, F1 places L(J) and R(J) in O. The starting site cell x=cell(s(J)) is also cell(e(L(J))), because r_T and op preserve that cell. The ending site is y=cell(e(J)). D3 gives both points to this orbit. Define the independent lower box

β⁺(J)=Hull(β(L(J)),β(J),β(R(J)),Point(x),Point(y)),

where raw β is `intervalBox`. Then:

**(B1)** `BoundingBox.Below β⁺(J) (orbitBox O)`.

Proof: membership of the three intervals supplies each raw support; the two entry-end witnesses supply the site cells; `orbit_box_exact` and the hull calculus give containment. Empty intervals contribute none, not an origin point. Repeated labels/sites are harmless by hull idempotence. The result needs h and final orbit membership, no Γ, STAR or stronger geometry. Calling L,R Γ flanks requires the separate old ownership conditions (or STAR with oldOwner(J)=K≠γ).

**(B2), whole old-component retention:** if K is a represented old class and every interval with owner₀=K lies in final O, then Support_old(K)⊆OrbitSupport(O), hence Box_old(K)≤Box(O). A paper proof covers every old arc: an unexchanged arc belongs to a retained raw interval; a removed arc supplies an entry endpoint at its F-cell, which contributes a new arc there. This is containment of **cells**, not equality or inclusion of old and new arc sets.

There is still an explicit new formal obligation: prove the old-owner support decomposition in terms of fixed intervals and old visits. One route reuses C1 on the unswitched frame and transports extracted segments using outside agreement; another uses the existing finite arc trajectories and C2's old current reconstruction. Do not assert that D3 already contains an arbitrary-current support/box API. This finite geometric transfer needs no Jordan theorem and no stronger h. B2 alone does not guarantee a retained companion or a bin change in every lap.

The implications must be kept separate:

| Proposed implication | Valid conclusion / falsification |
|---|---|
| Route incidence | Same native/current affected curve, under H1 and outside agreement. |
| Attachment incidence | Same invariant interaction block; not necessarily same final curve. |
| All K intervals retained | Cell support and box containment, conditional on the new old-support transfer; not arc-set persistence. |
| Extra supporting cells | May all lie inside the old box; strict box growth does not follow. |
| Strict box growth | May leave D=max(xmax−xmin,ymax−ymin)+1 unchanged. |
| Increased inclusive diameter | May remain in the same power-of-two bin. |
| Attached at a local site | No lower bound on macroscopic excursion beyond B1 and supplied geometry. |

For paper arithmetic only, if β₀⊆B are nonempty exact boxes and k=floor(log₂ D(β₀)), equality of bins is equivalent to D(B)<2^(k+1); promotion requires D(B)≥2^(k+1). Here D uses **inclusive** coordinate lengths. A coordinate difference xmax−xmin crosses this threshold at 2^(k+1)−1, so “span” must not silently mean the non-inclusive difference. We do not implement a diameter/bin API or prove a bin-promotion theorem during D5a.

Minimal arithmetic controls: the box of {(0,0),(4,0)} has D=5. Adding (2,1) strictly enlarges its box but leaves D=5. Adding (5,0) raises D to 6, still floor(log₂ D)=2. These are exact paper calculations, not claims about an actual selected LLRR companion. The independently computed Truchet retention in §10 additionally shows new physical support with no box enlargement.

“Nothing finer than κ is additive” needs a precise reading. Native final orbits always give a finer sum of curve counts. H4 supplies the finest **factor-wise invariant** partition available from the independent base/factor incidence. A box is a hull, not a sum over companion contributions. No universal impossibility theorem about other observables or decompositions follows.

## 9. Claim matrix and proposed theorem obligations

Classes: **1** existing kernel result; **2** short paper corollary, not yet a named D5 theorem; **3** new finite combinatorics; **4** new geometric/planar argument; **5** additional dynamical assumptions; **6** false, ambiguous or unsupported. Packaging a class-2 result still requires new Lean proofs/audit if later authorised.

| ID | Statement / exact hypotheses | Class; dependencies; proof and risk |
|---|---|---|
| K1 | Canonical I/e/s, current π_U and native relation | 1; D1/D4b names in §2. h; arbitrary U algebra. |
| K2 | Current native classes ↔ affected U-curves | 1; `currentIntervalOrbitReconstructionBijection`; h and outside agreement. |
| K3 | Physical complementary switch and same-current-orbit split | 1; `physical_local_routing`, `current_split_iff_interval_orbit`; distinct old entries/partners or current agreement as appropriate. |
| N1 | Old visit ↔ actual old arc in F; transported other-local-arc involution | 2/3; `arc_eq_iff`, `internal_entry`, `oppositeEntry_distinct`; normalise by the internal matching, never by S. All T,F; interval statements use h. High confidence. |
| N2 | π_T(in(v))=out(v); owner₀(in(v))=owner₀(out(v)) | 2; physical old R_T and start bijection, frozen successor/native class laws. out is independently exit-defined. h. High confidence. |
| N3 | F1's universal predecessor/successor flanks, with no Γ | 2; complementary actual tiles and D1 inverse laws. h, final full exchange; all J including empty/fixed. High confidence; wrong incoming/outgoing labelling is the main risk. |
| N4 | H_route connectivity iff current native relation; quotient bijection | 3; independent R_U incidence, successor formula and native equivalence. h,U; physical bridge additionally outside agreement. High confidence; retain loops and parallel arcs. |
| N5 | H_site block invariance for base and every selected factor; final restriction | 3; independent incidence paths, exact two-label support, finite product. Physical h,U₀,A⊆F; no STAR. High confidence; include inverse preservation and isolated vertices. |
| N6 | Final-orbit→interaction-component surjection and restricted-orbit decomposition | 3; N5, quotient lifts and represented nonempty blocks. Same hypotheses. High confidence; injectivity is false. |
| N7 | H4 finest common invariant partition | 3; induction on incidence paths and orbit powers. Same base/factors; not invariance under the final product alone. High confidence. |
| N8 | D preserves γ subset and fixes companion rotations; single-site flanks in one piece | 2/3; old ownership, STAR, D-only support and product locality. h,γ,STAR. High confidence; full-F carrier essential. |
| N9 | H_site(U_D,F∖D) components ↔ H_piece components | 3; N8, nonempty companion site fibres, bipartite path contraction. h,γ,STAR. Medium/high; repeated sites and isolated pieces require explicit cases. |
| N10 | Γ-labelled flanking criterion for old K interval J | 2/3; N3 plus oldOwner(J)=K≠γ and Γ ownership of the other entry at both endpoint sites; STAR is a sufficient global condition. h; final exchange. High confidence. |
| N11 | B1 finite flanking-box lower bound | 2/4; N3, D3 exact support and `hull_below`. h,final orbit containing J. High confidence; use same-cell physical entry witnesses. |
| N12 | B2 whole old-component cell/box retention | 4, finite geometry rather than Jordan; old-owner support decomposition and C1/C2 transport. h,K,all K intervals in O; no new termination. Medium until the transport interface is reviewed. |
| N13 | One final native orbit per interaction block under a site-multigraph forest hypothesis | 3, optional; start with one base cycle per vertex, each forest edge joins different prefix blocks; inductively use the cycle-join lemma/physical C2 bridge. Exclude loops and parallel-edge cycles explicitly. Not needed for P4. Medium; do not assume it from simple hyperedge connectedness. |
| X1 | Connected H_piece ⇒ one final curve | 6, false; four-label/two-site counterexample below. |
| X2 | Same physical cell ⇒ same curve / same attachment block | 6, false; frozen shared-cell native/curve example. |
| X3 | Final H_piece blocks invariant during every exchange order's prefixes | 6, false; frozen singleton shared before/after. |
| X4 | Strict box growth ⇒ bin promotion; attachment ⇒ growth | 6, false; arithmetic and finite physical controls. |
| G1 | Same-side chords cannot interleave; every D site is a split | First needs 4; second false in general. Require an actual quarter-arc embedding, Jordan complement/side data and disjoint chord interiors for the first. Neither follows from permutation algebra. |
| DYN | Static γ/STAR/site contacts equal the selected LLRR companion population | 5; marked traversal/state and exchange eligibility needed. Not an initial D5b theorem. |

Exact prospective Lean signatures and module dependencies are in the implementation plan. No hypothesis asserts the desired final hypergraph/orbit correspondence. STAR states only old arc incidence, and retention states a separately checkable interval-membership condition.

## 10. Negative controls and finite certificates

Status labels: **KERNEL** = existing frozen declaration, reaudited; **PAPER** = explicit mathematical consequence, no new Lean theorem; **COMPUTED** = new standard-library finite calculation matching the frozen tile/cross tables, not kernel verification. No reference simulation was run. General Truchet constructions are not claimed reachable as the designated exchange set of an actual LLRR lap.

| Required case | Result and status |
|---|---|
| F=∅ | I and native quotient empty: `no_interval_of_empty`, `OrbitExamples.empty_no_orbits_or_affected_curves`, `current_empty_orbit_count` — KERNEL. H_route/H_site have no vertices; marked γ branch has no inhabitant, not an extra Γ component. |
| One switched cell | Exactly two intervals; `SwitchExamples.singleton_blank_before/after` gives old id and final transposition, while `singleton_shared_before/after` gives old transposition and final id — KERNEL. Final attachment is not invariably a join. |
| Adjacent sites with an empty segment | `SwitchExamples.adjacent_empty_D`, `adjacent_return_lengths`, `OrbitExamples.adjacent_empty_segment_in_orbit` — KERNEL. Empty labels remain incidence vertices and flanks. The new two-site certificate below also has one raw length zero — COMPUTED. |
| Separated switched cells | `GeometricExamples.separated_segments`, `ReconstructionExamples.separatedComponentBijection`, `BoxExamples.separated_two_distinct_boxes` — KERNEL. General site graph applies. A single Γ touching every cell is an additional condition and need not exist in this example. |
| Shared-cell distinct arcs | `Configuration.arc_eq_iff`, `OrbitExamples.shared_cell_distinct_interval_orbits` and `BoxExamples.shared_two_distinct_orbit_boxes`, `shared_cell_distinct_native_supports` — KERNEL. The two final curves share (0,0), yet are distinct; a cell-contact clique is wrong. |
| Parallel S/R edges / fixed native orbit | `OrbitExamples.shared_interval_fixed`, `shared_native_orbit_singleton`, `shared_two_distinct_singleton_full_orbits` — KERNEL. Keep the H_route loop, one native class and both full-Q classes. |
| Same permutation, changed geometry | Same fixed cell-side labels, S, R_old, R_final and π in certificate C2 below, with different raw/final boxes — COMPUTED; consistent with referee3 S3(a) paper construction. No existing Lean translation/minimality theorem is claimed. |
| Attachment without box enlargement | Certificate C3: two old curves join, additional cells enter the larger companion's support, its box stays [-2,1]² — COMPUTED. |
| One attachment block with two curves | Certificate C1: two sites of one old companion, one piece, two final 2-cycles — COMPUTED plus a direct PAPER permutation multiplication. |
| All raw supports empty | Frozen `BoxExamples.square_interval_empty`, `square_native_box`, `omitted_exchanged_cells_native_wrong` — KERNEL; exchanged-cell contributions are indispensable. This is not an origin-point convention. |

### C1. Two-site attachment does not determine one final curve

Use the blank checkerboard T₀ (`neSw` on even cells, `nwSe` on odd cells). Let old T toggle cells {(-1,0),(-1,1)} relative to T₀, and let F={(0,0),(0,1)}. Labels 0,1,2,3 have entry ends (0,0,N),(0,0,S),(0,1,E),(0,1,W). Extracted S pairs these entries respectively with (0,1,S),(0,1,N),(0,0,E),(0,0,W). Raw arc counts are 0,8,2,2; reverse-port counts agree.

π_old=(0 2)(1 3), τ_(0,0)=(0 1), τ_(0,1)=(2 3), π_final=(0 3)(1 2).

Choose γ=(0 2), K=(1 3). Both cells are singly attached; D=∅. H_piece has one piece and one unary companion hyperedge with two site incidences, hence one block. Final native classes are {0,3} and {1,2}. Either site alone merges the two old cycles; the second splits the resulting cycle. This falsifies component/orbit equality even with STAR, physical non-crossing tile pairings and an empty retained segment.

The old γ curve has four directed arcs and box [0,1]². The old K has twelve and box [-2,0]×[-1,2]. Final curves have periods 4 and 12 and boxes [-1,0]×[0,1] and [-2,1]×[-1,2]. Both final curves use an arc at each site. Trace certificates are included in the appendix; the computation checked all eight port first returns and every repeated endpoint. A new Lean certificate is a proposed later example, not supplied during D5a.

### C2. Identical cell-labelled permutation data can hide different boxes

Fix F={(0,0)} and entry labels N,S. Compare T₀ with T₁=toggle(T₀,(1,1)). At F both use the same old tile. In both cases S pairs N↔E and S↔W, π_old=id, π_final=(N S), and both R matchings at F are identical.

T₀'s raw interval boxes are [0,1]² and [-1,0]²; T₁'s are [0,2]² and [-1,0]². Final boxes are [-1,1]² and [-1,2]², respectively. First-return lengths at N,E,S,W are (3,3,3,3) and (7,7,3,3). Old directed-curve periods are (4,4) and (8,4); final periods are 8 and 12. Thus an abstract permutation, or even the cell-labelled matchings without segment decorations, does not determine geometric attachment extent or boxes. The full T frames are distinguishable; the claim concerns the information-losing projection, not equality of configurations.

### C3. Physical attachment with new support and no box growth

Let old T toggle {(-1,-1),(0,0)} relative to blank, and F={(-1,0)}. At the odd cell, entries E and W lie on different old curves. The E curve K has period 12, box [-2,1]²; the W curve γ has period 4, box [-2,-1]×[0,1]. After toggling the site the joined curve has period 16, support exactly the union of both old supports, and box [-2,1]². Relative to K it adds cells (-2,0),(-2,1),(-1,1), all within that box. It retains K's one interval whole but has no strict box enlargement or diameter increase. All four first-return paths were checked (maximum raw length 11).

### Reproducibility of new calculations

The ignored analysis script `.lake/phase3_D5a/controls.py` uses only the frozen eight `Tile.mate` table entries, `cross`, and the parity entry rule. A directed loop follows cross(internal(entry)) until it returns; an S first-return path begins at cross(port), follows cross(internal(dart)) off F, and stops at the first F-cell. Every S pair was checked involutive and colour reversing. The search bound 512 is only a guard: these recorded walks closed with the displayed finite periods/returns; no unclosed case is asserted verified. The exact successful inputs and directed walks are embedded below so the specification does not depend on retaining the ignored search files. An earlier guessed two-site configuration did not have the requested cycle pattern; it was not used as a counterexample. Search then produced C1's explicit successful configuration.

## 11. Questions for mathematical review

1. Approve the distinction H_route exact curves versus H_piece invariant interaction blocks, and reject a general H_piece/final-orbit bijection.
2. Confirm whether Γ is supplied as an old affected class and STAR is an explicit conditional general-Truchet hypothesis. No LLRR selection bridge is presently kernel verified.
3. Approve the visit/actual-arc identity model and its old/current/switched type tags. Is any intended attachment outside F? If so, raw arc incidence rather than boxes is required.
4. Preserve different companions, repeated sites, unary hyperedges, isolated pieces and empty intervals. Decide whether public incidence darts name one site plus both flank fields, or both flank roles separately; connectivity agrees after N8.
5. Confirm D-first locality applies to final reconstruction and subsequent site subsets, not every arbitrary chronological prefix.
6. Approve “finest common invariant partition of π_D and remaining factors” as the exact independence statement; remove the unrestricted “no finer additivity” wording.
7. Review the proposed old-owner support transfer before authorising whole-companion retention. Initial D5b can omit it.
8. Keep B1 as an exact final support/box lower bound; no current-box, diameter/bin or macroscopic-growth theorem is part of the minimal checkpoint.
9. Decide whether to kernel-certify C1–C3 later. Their general tile configurations satisfy the stated finite frame tests, but no actual LLRR lap realisation is claimed.
10. Any same-side/noncrossing claim needs an additional physical embedding/Jordan-side package: two disjoint chord interiors on one side of an embedded Jordan curve should have noninterleaving endpoint order. Integer boxes and permutation surgery do not supply this theorem. It is unnecessary for N1–N11 and remains deferred.

The [implementation plan](phase3_D5a_implementation_plan.md) recommends a small generic first checkpoint, followed by finite routing and interaction blocks. No D5b or subsequent milestone is authorised by this specification.

## Appendix A — finite physical trace certificates

These walks are newly computed certificates for paper checking, not Lean proofs. Period closure applies cross(internal) to the last listed entry and returns to the first. Each listed dart identifies an actual local arc; repeated cell coordinates do not merge them.

### C1 two-site attachment

**old_curve_0**, period 4, extrema [0, 1, 0, 1]:

`(0,0,N) → (1,0,W) → (1,1,S) → (0,1,E)`

**old_curve_1**, period 12, extrema [-2, 0, -1, 2]:

`(0,0,S) → (-1,0,E) → (-1,1,S) → (0,1,W) → (0,2,S) → (-1,2,E) → (-1,1,N) → (-2,1,E) → (-2,0,N) → (-1,0,W) → (-1,-1,N) → (0,-1,W)`

**final_curve_0**, period 4, extrema [-1, 0, 0, 1]:

`(0,0,N) → (-1,0,E) → (-1,1,S) → (0,1,W)`

**final_curve_1**, period 12, extrema [-2, 1, -1, 2]:

`(0,0,S) → (1,0,W) → (1,1,S) → (0,1,E) → (0,2,S) → (-1,2,E) → (-1,1,N) → (-2,1,E) → (-2,0,N) → (-1,0,W) → (-1,-1,N) → (0,-1,W)`

| First-return port | Endpoint | Raw arc count |
|---|---|---|
| (0,0,N) | (0,1,S) | 0 |
| (0,0,E) | (0,1,E) | 2 |
| (0,0,S) | (0,1,N) | 8 |
| (0,0,W) | (0,1,W) | 2 |
| (0,1,N) | (0,0,S) | 8 |
| (0,1,E) | (0,0,E) | 2 |
| (0,1,S) | (0,0,N) | 0 |
| (0,1,W) | (0,0,W) | 2 |

### C3 no box growth

**old K:**

`(-1,0,E) → (-1,-1,N) → (-2,-1,E) → (-2,-2,N) → (-1,-2,W) → (-1,-1,S) → (0,-1,W) → (0,0,S) → (1,0,W) → (1,1,S) → (0,1,E) → (0,0,N)`

**old γ:**

`(-1,0,W) → (-1,1,S) → (-2,1,E) → (-2,0,N)`

**joined final:**

`(-1,0,E) → (-1,1,S) → (-2,1,E) → (-2,0,N) → (-1,0,W) → (-1,-1,N) → (-2,-1,E) → (-2,-2,N) → (-1,-2,W) → (-1,-1,S) → (0,-1,W) → (0,0,S) → (1,0,W) → (1,1,S) → (0,1,E) → (0,0,N)`

| First-return port | Endpoint | Raw arc count |
|---|---|---|
| (-1,0,N) | (-1,0,W) | 3 |
| (-1,0,E) | (-1,0,S) | 11 |
| (-1,0,S) | (-1,0,E) | 11 |
| (-1,0,W) | (-1,0,N) | 3 |

### C2 same matchings, different boxes

**T0 final**, period 8:

`(0,0,N) → (-1,0,E) → (-1,-1,N) → (0,-1,W) → (0,0,S) → (1,0,W) → (1,1,S) → (0,1,E)`

**T1 final**, period 12:

`(0,0,N) → (-1,0,E) → (-1,-1,N) → (0,-1,W) → (0,0,S) → (1,0,W) → (1,1,S) → (2,1,W) → (2,2,S) → (1,2,E) → (1,1,N) → (0,1,E)`

## Appendix B — selected exact frozen kernel types

These are read from the accepted v2.0 inventory and reproduced byte-identically by the D5a baseline probe. They remain existing declarations; this appendix does not create D5 Lean theorems.

[TurmiteLean.Phase2.interval_exactly_one_entry_exit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:192)

```lean
TurmiteLean.Phase2.interval_exactly_one_entry_exit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  (∃ p,
      (TurmiteLean.SegmentExtraction.matching T F h).edge p.val = I ∧
        ∀ (q : TurmiteLean.Phase2.EntryPort F), (TurmiteLean.SegmentExtraction.matching T F h).edge q.val = I → q = p) ∧
    ∃ p,
      (TurmiteLean.SegmentExtraction.matching T F h).edge p.val = I ∧
        ∀ (q : TurmiteLean.Phase2.ExitPort F), (TurmiteLean.SegmentExtraction.matching T F h).edge q.val = I → q = p
```

[TurmiteLean.Phase2.current_successor_formula](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:85)

```lean
TurmiteLean.Phase2.current_successor_formula : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h U I =
    (TurmiteLean.SegmentExtraction.matching T F h).edge
      ((TurmiteLean.SequentialRepairing.localMatching U F).mate (TurmiteLean.Phase2.intervalEnd T F h I).val)
```

[TurmiteLean.Phase2.physical_local_routing](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:185)

```lean
TurmiteLean.Phase2.physical_local_routing : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (a c : TurmiteLean.Phase2.EntryPort F) (b d : F.Port),
  a.val.cell = c.val.cell →
    a ≠ c →
      (TurmiteLean.SequentialRepairing.localMatching T F).mate a.val = b →
        (TurmiteLean.SequentialRepairing.localMatching T F).mate c.val = d →
          TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h a) =
              (TurmiteLean.SegmentExtraction.matching T F h).edge d ∧
            (TurmiteLean.Phase2.intervalStart T F h
                    (TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h a))).val =
                d ∧
              TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h c) =
                  (TurmiteLean.SegmentExtraction.matching T F h).edge b ∧
                (TurmiteLean.Phase2.intervalStart T F h
                      (TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h c))).val =
                  b
```

[TurmiteLean.Phase2.current_switch_right](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:242)

```lean
TurmiteLean.Phase2.current_switch_right : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val) I =
    TurmiteLean.Phase2.currentSuccessor T F h U (TurmiteLean.Phase2.intervalEndSwitch T F h x I)
```

[TurmiteLean.Phase2.current_switch_left](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:251)

```lean
TurmiteLean.Phase2.current_switch_left : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val) I =
    TurmiteLean.Phase2.intervalStartSwitch T F h x (TurmiteLean.Phase2.currentSuccessor T F h U I)
```

[TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:216)

```lean
TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (U : TurmiteLean.Configuration) →
        TurmiteLean.SequentialRepairing.AgreeOutside T U F →
          TurmiteLean.Bijection (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U) (F.AffectedComponents U)
```

[TurmiteLean.Phase2.current_split_iff_interval_orbit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:255)

```lean
TurmiteLean.Phase2.current_split_iff_interval_orbit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    ∀ (x : F.CellIn),
      TurmiteLean.LocalSurgery.Split U x.val ↔
        TurmiteLean.Phase2.CurrentIntervalOrbit T F h U
          (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellFirstEntry F x))
          (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellSecondEntry F x))
```

[TurmiteLean.Phase2.orbit_support_intervals](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalSupportReconstruction.lean:126)

```lean
TurmiteLean.Phase2.orbit_support_intervals : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h)
  (c : TurmiteLean.Cell),
  TurmiteLean.Phase2.OrbitSupport T F h O c ↔
    ∃ I,
      TurmiteLean.Phase2.InOrbit T F h O I ∧
        (TurmiteLean.Phase2.IntervalSupport T F h I c ∨ (TurmiteLean.Phase2.intervalEnd T F h I).val.cell.val = c)
```

[TurmiteLean.Phase2.orbit_box_curveBox](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:79)

```lean
TurmiteLean.Phase2.orbit_box_curveBox : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  TurmiteLean.Phase2.orbitBox T F h O =
    TurmiteLean.BoundingBoxReconstruction.curveBox T F h
      ((TurmiteLean.Phase2.intervalOrbitReconstructionBijection T F h).toFun O)
```

[TurmiteLean.Phase2.OrbitExamples.shared_cell_distinct_interval_orbits](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstructionExamples.lean:100)

```lean
TurmiteLean.Phase2.OrbitExamples.shared_cell_distinct_interval_orbits : (TurmiteLean.GeometricExamples.origin
        TurmiteLean.Side.north).cell =
    (TurmiteLean.GeometricExamples.origin TurmiteLean.Side.south).cell ∧
  TurmiteLean.Phase2.intervalOrbitClass TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates
        (TurmiteLean.Phase2.intervalOfEntry TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase2.Examples.singleNorthEntry) ≠
      TurmiteLean.Phase2.intervalOrbitClass TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates
        (TurmiteLean.Phase2.intervalOfEntry TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase2.Examples.singleSouthEntry) ∧
    (TurmiteLean.Phase2.intervalOrbitReconstructionBijection TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates).toFun
        (TurmiteLean.Phase2.intervalOrbitClass TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
          (TurmiteLean.Phase2.intervalOfEntry TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
            TurmiteLean.Phase2.Examples.singleNorthEntry)) ≠
      (TurmiteLean.Phase2.intervalOrbitReconstructionBijection TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates).toFun
        (TurmiteLean.Phase2.intervalOrbitClass TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
          (TurmiteLean.Phase2.intervalOfEntry TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates
            TurmiteLean.Phase2.Examples.singleSouthEntry))
```

[TurmiteLean.Phase2.SwitchExamples.singleton_shared_before](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:321)

```lean
TurmiteLean.Phase2.SwitchExamples.singleton_shared_before : ∀ (i : Fin 2),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.GeometricExamples.sharedOld
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i) =
    TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
      TurmiteLean.GeometricExamples.shared_terminates (TurmiteLean.Phase2.SwitchExamples.singleSwap i)
```

[TurmiteLean.Phase2.SwitchExamples.singleton_shared_after](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:326)

```lean
TurmiteLean.Phase2.SwitchExamples.singleton_shared_after : ∀ (i : Fin 2),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates
      (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld)
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i) =
    TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
      TurmiteLean.GeometricExamples.shared_terminates i
```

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

### Protected reference hashes

| Exact read-only path | SHA-256 |
|---|---|
| `/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md` | `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c` |
| `/Users/liamwelsh/Claude/vant-hunts/THEOREM.md` | `2ea5f1b421e0ea4f992c4d86cecab90de7caa1fe8f5f19267ba806089b47365d` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_blind_derivation_2026-10-11.md` | `78c92fd2df6914af80406323420c8a87e948b8637faa1bca0397da607f090db2` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_report_2026-10-11.md` | `9e94a7767bb2a1df218fe03af463b6052f60b375b01fa27a05f148efc2cb791c` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_blind_derivation_2026-10-11.md` | `5c55985b1c62daf79366754d40be992275382c39285e950f9afd8db07a300995` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_report_2026-10-11.md` | `108cc453e578e690330b3fde145866814c2123d8c05c062f4696616795ac2c13` |
