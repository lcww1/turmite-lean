# D5b.4a — Marked Γ, STAR, self-surgery pieces and companion attachments

Specification for mathematical review, 2026-10-14. **No D5b.4b implementation is included.** D5b.3 is accepted unchanged. This document and the accompanying implementation plan are the only new non-ignored files.

## 1. Decisions and evidence conventions

A canonical piece carrier exists on the fixed full-F intervals. Restrict the D-only current permutation to the intervals owned by the marked old orbit γ. Prove preservation before taking its native orbit quotient. This quotient is canonically equivalent to the γ part of the full intermediate quotient. Other old orbits remain intact. STAR is needed for the companion attachment reduction, rather than for this restriction itself.

Companion rotation means directed rotation of that companion's **old visits/sites**. It induces a rotation of the corresponding **Γ incoming attachment slots**, not a permutation of Γ pieces. Repeated sites on one piece are essential. The companion hypergraph records invariant blocks; it generally has several final curves in one connected component.

Evidence labels used throughout:

| Label | Meaning |
|---|---|
| `kernel verified previously` | Existing declaration in the accepted A–C2, Phase II or D5b.1–D5b.3 inventories, reproduced by the fresh audit. |
| `paper proof` | Derivation supplied here, including corollaries of existing results; no new Lean theorem has been created. Definitions in a section with this label are proposed mathematical definitions. |
| `finite calculation` | Explicit finite physical or permutation calculation, independently executed in ignored project outputs; not a new kernel certificate. |
| `conjectural` | Unresolved formulation or additional premise requiring review. |
| `false` | A proposed unconditional statement contradicted by the specified control. |

All mathematical claims in §§3–8 have status `paper proof` unless individually labelled otherwise. §2 lists existing kernel facts; §9 distinguishes the exact provenance of each control. §10 records rejected/open claims separately. Definitions are not assumptions of their eventual conclusions.

## 2. Sources and accepted correspondence

Read-only primary sources are `/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md`, corrected §12gj v2, §§12gl–12gm and §12gn; `THEOREM.md`; and the referee3/referee4 reports and blind derivations in `vant-hunts/results/theory/`. The approved D5a specification/plan, all three D5b reports and their exact inventories were also read. The corrected full-F convention, native 2M orbit convention and shared-cell correction take precedence over superseded statements. Empirical referee checks are not Lean proofs.

| Manuscript / approved proposal | Existing interface, status `kernel verified previously` | Use and boundary |
|---|---|---|
| §12gj v2 half-edges and empty intervals; §12gm §0, P1; §12gn | `Phase2.intervalEntryBijection`, `intervalStartBijection`, `interval_exactly_one_entry_exit`; `segment_edge_cardinality` | Fixed S-edge carrier with 2M labels, including empty segments; no factor of two in native interval classes. |
| §12gm P2–P3 | `Phase2.currentSegmentPermutation`, `current_successor_formula`, `current_switch_right`, `interval_end_switch_support`, `end_product_perm` | Actual local pairings, right end-factor composition and same-family order independence. |
| P1's physical interpretation and corrected partial reading | `Phase2.currentIntervalOrbitReconstructionBijection`, `current_reconstruction_class`, `current_interval_orbit_iff_curve` | Native current orbits correspond to actual curves meeting full F, given outside-F agreement. |
| D5a N1–N3; corrected unified P3 | `Phase3.oldVisitArcBijection`, `other_old_arc_distinct`, `exactly_two_old_arcs`, `old_visit_flanks`, `old_incoming_outgoing_owner`, `final_visit_routing`, `final_flanking_predecessor`, `final_flanking_successor` | Actual old arcs, independently defined in/out intervals, exact physical switch direction. No marked Γ or STAR theorem yet. |
| D5a N4 | `Phase3.route_connected_iff_native`, `routeOrbitBijection`, `routeAffectedBijection` | Routing incidence has exact native/curve connectivity; this is H_route, not H_piece. |
| D5a N5–N7; P4 locality | `Phase3.selected_successor_factorisation`, `selected_bijection_order_independent`, `interaction_blocks_order_independent`, `nativeToInteraction`, `native_to_interaction_surjective`, `interactionOrbitDecomposition`, `interaction_finest_common_invariant` | General H_site blocks and orbits within blocks. It supplies no marked selection, STAR or H_piece equivalence by definition. |
| D5a N8–N10; §12gm P4(i),(ii), referee4 blind P4(a),(c),(d) | **New obligations** in §§4–8 | Restriction, intact companions, same-piece incidence and bipartite reduction. |
| Referee4 chord correction; §12gn | Existing current join/split criterion and cycle-count law | Self-sites can cause joins as well as splits. Jordan sides/noncrossing are a separate topology interface. |
| §12gg lap/companion interpretation | **Missing dynamical bridge** | Selecting the intended γ and the exchanged cells requires LLRR state/traversal assumptions. |
| P5 / D5a N11–N12 | D3 exact support/boxes and existing universal flanks | Geometry belongs to D5b.5. No growth or promotion premise is imported here. |

Names abbreviated `Phase2`/`Phase3` mean `TurmiteLean.Phase2`/`TurmiteLean.Phase3`. Current printed inventories contain 72, 144 and 297 cumulative Phase III named declarations after D5b.1, .2 and .3 respectively. They contain no Γ/STAR declarations. Exact types, not manuscript naming similarities, govern reuse.

Reference passages: MECHANISM lines 17613–17712 (corrected skeleton), 17841–17898 (P1–P3), 17900–17921 (P4), 17953–17975 (§12gn); referee4 blind lines 209–295 (rotation, pieces and locality), 297 onward (chord correction); referee4 report §§2.2, 2.4 and 3.1–3.3 (full-F, shared cells and native direction). The lap-specific discussion is MECHANISM §12gg, especially 17373–17381 and 17506–17528. Referee3's older midpoint/count conventions are superseded.

## 3. Fixed frame and the marked old orbit

### 3.1 Carriers and direction

Fix only `T : Configuration`, `F : ExchangedCells` and `h : SegmentExtraction.Terminates T F`. No stronger finiteness, planarity or dynamical premise is required. Set

\[
P=F.\mathrm{Port},\quad S=\mathrm{matching}(T,F,h),\quad
\mathcal I=S.\mathrm{Edge},\quad E=\mathrm{EntryPort}(F),\quad X=\mathrm{ExitPort}(F).
\]

Use the existing canonical maps e=`intervalEnd`, s=`intervalStart`, j=`intervalOfEntry`. Entries are N/S at even cells and E/W at odd cells. Every interval has a distinct entry end and exit start, including a zero-arc interval. Physical forward traversal runs from its exit start towards its entry end, then through the current local arc. For arbitrary U write

\[
\pi_U=\mathrm{currentSuccessor}(T,F,h,U),\qquad
\pi_U(I)=\operatorname{edge}_S(R_U(e(I))).
\]

On entries this is S∘R_U; on exit starts forward traversal is R_U∘S. Composition acts right to left. Native relation is independently defined by common forward iterates:

\[
I\sim_U J\iff\exists m,n:\pi_U^m(I)=\pi_U^n(J),\qquad
O_U=\mathrm{CurrentIntervalOrbitClass}(T,F,h,U),\quad [I]_U\in O_U.
\]

These frame facts have status `kernel verified previously`. The full-port product has two orbits per alternating component; its classes are not the piece or companion carrier.

### 3.2 Marking and old ownership

Propose `MarkedOldOrbit T F h := O_T`. A marking is an input γ in that existing quotient, **not** a supplied subset with assumed connectivity and not a selected new curve. Define

\[
o(I)=[I]_T,\qquad \mathcal I_\gamma=\{I:\mathcal I\mid o(I)=\gamma\}.
\]

The existing reconstruction bijection at U=T, with the reflexive outside agreement, maps γ to one actual affected old component. `current_reconstruction_class` identifies the owner of an interval through its actual entry half-edge. Thus the marking selects that old physical component uniquely, without an orbit representative or a new curve axiom. Every member of O_T has an interval representative by quotient induction, so \(\mathcal I_\gamma\) is nonempty. If F is empty, `no_current_native_orbit_of_empty` excludes γ. No default origin or phantom Γ is introduced.

Use **actual** D5b.1 objects:

\[
V=\mathrm{OldVisit}(F),\quad A_T=\mathrm{OldArcInF}(T,F),\quad
\alpha=\mathrm{oldVisitArcBijection}(T,F),\quad \operatorname{op}=\mathrm{oppositeEntry}(F).
\]

Let in(v)=`incomingOld`, out(v)=`outgoingOld`, independently defined using j and old R_T plus s⁻¹. Put

\[
o_V(v)=o(\mathrm{in}(v)),\qquad o_A(a)=o_V(\alpha^{-1}(a)).
\]

The existing owner theorem gives \(o(\mathrm{out}(v))=o_V(v)\). Its physical meaning follows from `old_arc_visit_global`, `old_arc_entry_realizes` and the old reconstruction class formula: the actual arc a belongs to the affected old component corresponding to o_A(a). Arc equality and owner equality remain different predicates. `otherOldArc` gives a distinct arc even when both owners equal γ.

### 3.3 STAR and exhaustive site classification

For x∈F let \(v_{x,0}\), \(v_{x,1}\) be `cellFirstEntry` and `cellSecondEntry`; write \(I_{x,b}=\mathrm{siteInterval}(T,F,h,x,b)=\mathrm{in}(v_{x,b})\). Define

\[
\mathrm{STAR}(\gamma):\iff\forall x:F.\mathrm{CellIn},\quad
o(I_{x,0})=\gamma\ \lor\ o(I_{x,1})=\gamma.
\]

By `oldVisitArcBijection` and `exactly_two_old_arcs`, this is equivalent to: at least one of the two **distinct actual old arcs at every x** has owner γ. It makes no claim that there are two old curves at x.

Define Self(x) by both equalities, and Single(x) by their exclusive disjunction. Under STAR exactly one classification holds. Proof: decide the two owner equalities; the neither case contradicts STAR, both gives Self and each remaining case gives Single. Set D={x:Self(x)}, A={x:Single(x)}. D and A partition F under STAR. Without STAR the additional neither-γ case exists; no theorem discards it.

At a Single site let g_x be its unique γ visit and k_x=`op(g_x)` its other visit. These are determined by the first/second entries and owner equality, not by an arbitrary orientation. Define \(K_x=o_V(k_x)\ne\gamma\). The choice is invariant under renaming the two entry slots. Different markings can produce different D, A and K_x. STAR does not follow from h or interaction connectivity. §9 supplies positive examples, marking-dependent failures, and a minimal two-cell failure for every marking.

For the manuscript's intended Γ_i, a later dynamical theorem must supply a lap/state, identify its old affected component with γ, identify its actual exchange set with F, and prove this incidence condition. A static lexicographic orbit choice would not supply that interpretation. No such selector is proposed here.

## 4. Canonical self-surgery pieces

### 4.1 Exact intermediate configuration

Enumerate all `F.CellIn` using the existing duplicate-free F list. Filter it by Self to obtain `selfSelection γ : SiteSelection F`. Define

\[
U_D=\mathrm{selectedConfiguration}(T,\mathrm{selfSelection}\ \gamma),\qquad
\pi_D=\pi_{U_D}=\pi_T\circ\prod_{x\in D}\tau_x^{\mathrm{end}}.
\]

The full-F carrier \(\mathcal I(T,F,h)\) remains unchanged. D is classified using **old** ownership. Do not re-extract a skeleton on D and do not dynamically reclassify sites after each toggle. Pointwise, U_D switches T exactly at D; outside F it equals T. Finiteness and duplicate-freeness follow from filtering F, rather than an extra assumption on D. Classical decidability of quotient equality is permissible for the filter.

The factorisation is an instance of `selected_successor_factorisation`. Equality of end-factor products for reordered lists follows from `end_product_perm`. Pointwise tile involutivity at distinct cells also shows equality of the physical configurations. Where implementations use different list witnesses, transport quotients through the identity on interval labels and the proved equality of successor maps; do not assume definitionally identical quotient types.

### 4.2 Restriction proof before quotient definition

**G1 (no STAR required).** Every D factor swaps two γ-owned intervals and fixes all others. The two-label support theorem proves this directly; Self supplies the two ownership equalities. π_T and its inverse preserve each old owner. Therefore

\[
o(I)=\gamma\iff o(\pi_D I)=\gamma,
\qquad o(I)=\gamma\iff o(\pi_D^{-1}I)=\gamma.
\]

If \(o(I)\ne\gamma\), each D factor fixes I, so \(\pi_D I=\pi_T I\). On that whole non-γ fibre π_T remains a bijection; hence its inverse there also agrees with π_D⁻¹. This last inference needs fibre preservation, rather than assuming that inverse products have the same syntactic order.

Package the restriction and its actual inverse as \(\pi_D^\gamma:\mathcal I_\gamma\simeq\mathcal I_\gamma\). Define Γ-piece native equivalence by common forward iterates of **this restricted bijection**, and let `GammaPiece γ` be its quotient. No component assignment or desired final locality enters that relation.

**G2.** Restricted powers project to full π_D powers. Consequently their native relation agrees with the full intermediate native relation on γ-owned labels. A full π_D class meeting γ contains only γ labels: if \(\pi_D^m I=\pi_D^n J\) and o(I)=γ, forward and inverse invariance imply o(J)=γ. Thus

\[
\mathrm{GammaPiece}(\gamma)\ \cong\
\{O:O_{U_D}\mid\exists I,\ o(I)=\gamma\land[I]_{U_D}=O\}.
\]

Both maps are quotient lifts of the inclusion/normalisation of a γ-owned representative; well-definedness follows from the preceding equivalence, and inverse identities follow by quotient induction. The existential predicate is used only for the full-quotient presentation after the closure proof. It does not encode the desired orbit correspondence.

**G3.** Each K∈O_T with K≠γ remains exactly one intact π_D class, with its pointwise interval rotation unchanged. Combining that identification with G2 yields

\[
O_{U_D}\ \cong\ \mathrm{GammaPiece}(\gamma)\ \sqcup\ \{K:O_T\mid K\ne\gamma\}.
\]

Proof: split any representative by o(I)=γ or otherwise. In the second case π_D powers equal old powers, and an intermediate class cannot mix with γ or another non-γ owner. Quotient induction gives coverage and inverse laws. This is valid even without STAR; STAR is later needed to make every K attached.

### 4.3 Comparing alternatives and order

The restricted quotient is the primary definition. The proved full-quotient subtype is equivalent and directly connects to actual intermediate curves via `currentIntervalOrbitReconstructionBijection` and the derived outside agreement. A physical routing incidence graph with the actual U_D pairings, restricted to γ material **after G1**, gives an equivalent component presentation by D5b.2. It must include the new D-site reconnections.

Simply cutting the old γ cyclic word at every D visit without reconnecting it produces open runs, generally not pieces. The two-self-site physical control in §9 has four such runs and only one intermediate piece. A separately constructed cut graph is acceptable only if it includes both actual complementary connections and proves equivalence with the restricted permutation. There is no need to introduce it for D5b.4b.

Different D orders yield the same restricted permutation and canonically the same piece partition. Chronological intermediate partitions and join/split events need not agree. All commutation arguments here use the fixed **end** family. They do not assert mixed start/end commutation, which is already contradicted by the adjacent example.

The corrected manuscript's count has a finite `paper proof`: if d=|D| and j_D counts joins during any complete D-only order, the initial γ restriction has one cycle and every switch changes its cycle count by +1 or −1. Non-γ rotations remain intact at every D prefix, so the existing current cycle-count law yields q=1+d−2j_D and q≤d+1. The nonempty γ carrier ensures q≥1. Order independence of q makes the **total** j_D order independent; it does not identify each intermediate event or partition. This count corollary is optional, not needed to define pieces. The abstract cyclic-chord criterion q=d+1 iff noncrossing needs its own finite combinatorial lemma; interpreting chords as planar same-side paths needs the separate embedding/topology package.

Pieces are portions of the marked old orbit's **interval material**, not persistent identities of an old curve after splitting and not automatically final curves after companion switches. In particular, the D-first piece blocks need not be invariant at earlier chronological stages (§9 singleton split).

## 5. Companions, incidence and intact old rotation

### 5.1 Companion carrier and sites

Define `Companion γ := {K : O_T // K ≠ γ}`. It excludes untouched physical curves outside F, since O_T represents only curves meeting full F. Define

\[
\mathrm{CompanionSite}(K)=\{x:\mathrm{SingleSite}(\gamma)\mid K_x=K\}.
\]

**C1.** Under STAR every companion has a site. Represent K by I, use its ending visit e(I), and apply STAR at its cell. That visit has owner K≠γ, so the other visit has owner γ. This is a Single site assigned to K. Conversely every Single site has exactly one companion, since there are exactly two actual arcs and exactly one is γ's. A companion may have several sites. Two distinct companions cannot have the same Single site; different sites can have the same piece or companion label.

**C2 (local, no global STAR needed).** At a Single x no D factor moves \(a_x=\mathrm{in}(g_x)\), because its end cell is x∉D. Therefore

\[
\pi_D(a_x)=\pi_T(a_x)=\mathrm{out}(g_x)=b_x.
\]

Both a_x and b_x have old owner γ, and this successor step puts them in one Γ piece. The piece assignment p(x) is the restricted native class of a_x; using b_x gives the same answer. This proves well-definedness from locality; it is not a site-record field.

**Manuscript proof clarification (`paper proof` / `finite calculation` control):** referee4's blind P4(c), lines 268–270, literally says neither neighbouring Γ interval is an endpoint of a D transposition at a Single site. With the approved **end-label** factors, only the incoming interval a_x is necessarily fixed. The outgoing b_x may end at the next Self site. In §9.5 the Single site (0,1) has a_x=I₃, b_x=I₀, and the Self factor at (0,0) moves I₀ to I₁. The same-piece conclusion remains correct because π_D(a_x)=π_T(a_x); its proof needs no assertion that b_x itself is fixed by the product. This stronger literal proof sentence is not adopted as a future theorem. Corrected P4's locality statement remains the target, and no reference or historical document is edited.

For a non-γ interval J, `oldStartVisit J` and `oldEndVisit J` both have owner o(J), by the independent incidence inverses and old owner theorem. Under STAR the opposite visits at both endpoints are γ's. Hence L(J) and R(J), the previously defined old flanks, are γ-owned, and

\[
\pi_{\rm final}(L(J))=J,\qquad\pi_{\rm final}(J)=R(J).
\]

The equations have status `kernel verified previously`; their marked-Γ interpretation is a new `paper proof`. L(J) and R(J) can be on **different** pieces, because J can run from one site to a different site. C2 concerns the in/out γ pair **at a single site**, not both flanks of every companion interval.

### 5.2 What rotates and in which direction

For K≠γ define \(V_K=\{v:V\mid o_V(v)=K\}\). The incoming map is a bijection from V_K to the K-owned intervals. Define the directed old visit rotation

\[
\rho_K(v)=e(\mathrm{out}(v)),\qquad
\rho_K^{-1}(v)=\mathrm{oldStartVisit}(\mathrm{in}(v)).
\]

The independent incidence inverse laws prove both inverse identities. The old owner theorem proves subtype preservation. Since out(v)=π_T(in(v)) is a proved identity, this rotation is conjugate to π_T on K labels. It has exactly one native orbit: all K labels are in the old class K. Finiteness of the interval carrier makes this a finite cyclic order without selecting a starting index. No integer visit numbering is needed.

Under STAR a K visit at a cell is necessarily the unique companion visit of a Single site. Thus \(V_K\cong\mathrm{CompanionSite}(K)\), by cell projection and x↦k_x. Transport ρ_K to the **site rotation** σ_K. It sends x to the cell of the entry endpoint of out(k_x). This is old directed traversal to the next F-visit of K. Under STAR every F-visit of K is a companion site, so no additional first-return-to-a-selected-subset premise is required. Without STAR that assertion can fail; an attachment-subset rotation would require a separate first-return construction.

This cyclic order is combinatorially available from the archived physical permutation. It needs neither a new orientation choice nor a Jordan theorem. Reversing traversal replaces σ_K by its inverse; that change is not permitted while retaining the existing physical forward successor convention. The three-site control in §9 detects that error; one- and two-site tests cannot distinguish the two directions.

### 5.3 Exact attachment action and optional compressed permutation

**C3.** At x∈CompanionSite(K), actual local routing gives

\[
\pi_{\rm final}(a_x)=\mathrm{out}(k_x),\qquad
\pi_{\rm final}(\mathrm{out}(k_x))=b_{\sigma_K(x)}.
\]

For the second equality, the ending visit of out(k_x) is the next old K visit ρ_K(k_x). The full switch there feeds the γ outgoing interval of that next site. Equivalently use the universal flanking equation for J=out(k_x). This is why the manuscript uses the outgoing K_j rather than incoming K_{j−1}.

One can precisely describe the proposed rotation on Γ attachment slots:

\[
\theta_K(a_x)=a_{\sigma_K(x)},\qquad
\theta_K(I)=I\quad\text{for all other }I\in\mathcal I_\gamma.
\]

Distinct sites have distinct entry ends and hence distinct a_x. Transporting σ_K gives a bijection on these slots, extended by identity on the complement. Distinct companions have disjoint slot supports, so their θ_K commute. They need not induce permutations on **pieces**, since multiple slots of one piece can map into different pieces. No scalar piece-index rotation is asserted.

An optional further finite theorem is the Γ first-return permutation Ψ:

\[
\Psi(I)=\begin{cases}
\pi_{\rm final}(I),&o(\pi_{\rm final}(I))=\gamma,\\
\pi_{\rm final}^2(I),&\text{otherwise},
\end{cases}\qquad I\in\mathcal I_\gamma.
\]

STAR and the flanking equations imply every non-γ interval has a γ predecessor and a γ successor. Thus two consecutive non-γ labels are impossible in a final orbit. Ψ is the first positive return to γ, after one or two steps. Its inverse uses the analogous one-or-two backward steps; checking the two cases proves bijectivity. The preceding equations give the exact forward factorisation

\[
\Psi=\pi_D^\gamma\circ\prod_K\theta_K.
\]

Indeed labels ending at D sites are unaffected by θ and route as π_D; a label a_x at a Single site routes via one K interval to b_σ(x)=π_D(a_σ(x)). This exhausts γ labels under STAR. Compressing each intervening K label, or expanding it back, gives a bijection between Ψ native classes and full final native classes. Each full final class meets γ, since a non-γ representative reaches γ after one step. This orbit-compression theorem is a **new finite proof**, not D5b.3's block theorem and not a hypergraph-component theorem. It is optional for D5b.4b, subject to its own checkpoint; it is not needed to establish N8–N10.

This action needs the old site rotation and the interval slots of each Γ piece. An unordered hypergraph alone lacks those decorations. Claims about planar clockwise order, inside/outside, noninterleaving same-side chords, or actual LLRR chronological order need separate topology or dynamics. They are not assumptions needed for C3.

## 6. Typed Γ-piece hypergraph

### 6.1 Independent incidence definition

Under h, γ and STAR define H_piece with

| Object | Proposed carrier/map |
|---|---|
| Vertices | `GammaPiece γ` from §4's restricted native quotient |
| Hyperedges | `Companion γ`, retaining the old orbit identity |
| Incidence darts | \(\sum_{K:\mathrm{Companion}\ \gamma}\mathrm{CompanionSite}(K)\), equivalently all Single sites with their companion map |
| Vertex map | (K,x)↦p(x), the class of a_x; C2 proves independence from the choice of incoming/outgoing flank at x |
| Edge map | (K,x)↦K |
| Incidence predicate | ∃x∈CompanionSite(K), p(x)=P; retain the witness carrier alongside this predicate |

Define adjacency of pieces P,Q by an independently witnessed pair of sites x,y of the same K with p(x)=P, p(y)=Q. Its reflexive finite-walk closure defines `PieceConnected`, and its quotient defines `PieceComponent`. It is not defined by final orbit equivalence or by an assumed H_site component assignment.

Every companion edge has a nonempty dart fibre (C1). A companion attached only to one piece is a unary hyperedge, possibly with several different incidence darts. Different companions can have identical incidence sets (adjacent control). Preserve their identities. The incidence predicate by itself forgets multiplicities, so it is not the complete object used for rotation or reconstruction.

Isolated Γ pieces remain vertices and have reflexive components. A self-site D is already repaired in U_D, and is **not** added back as a remaining attachment edge. Keep its two old visits and actual arc identities as metadata. Adding a D edge between its resulting pieces would incorrectly reconnect a split. General H_site retains loops at same-base-orbit selected sites, and H_route retains parallel physical edges. In the STAR reduction the remaining site graph is bipartite with distinct piece/companion vertex types, so it has no one-edge graph loops; repeated incidences and parallel site edges are still retained. This is a proved typing distinction, not a silent deletion of loops.

### 6.2 Exact comparison with H_site

Take D5b.3's **base U_D**, with the remaining selection A=F∖D (equal to Single under STAR). G3 identifies all its base native vertices with

\[
\mathrm{GammaPiece}(\gamma)\sqcup\mathrm{Companion}(\gamma).
\]

Every selected site edge has one endpoint p(x) on the Γ side and one endpoint K_x on the companion side. The piece endpoint equality is C2; the companion endpoint uses intact old rotation. Consequently H_site(U_D,A) is canonically isomorphic, including its physical site edge IDs and two darts, to the **bipartite incidence multigraph** of H_piece. Its Bool dart order is transported to the γ/K role at each site, rather than globally assumed to be false/true.

**H1 (h,γ,STAR, all remaining Single sites).** There is a canonical bijection

\[
\mathrm{InteractionComponent}(T,F,h,U_D,A)
\cong\mathrm{PieceComponent}(\gamma).
\]

Proof: between piece vertices, a bipartite path is an alternating sequence P–K–Q. Contract each two-edge subpath to a hypergraph adjacency witnessed by its two actual sites. Conversely expand each such adjacency to those two site edges. Reflexivity retains isolated pieces. Every bipartite component has a piece: if represented by a companion, C1 supplies a site and its adjacent piece. Thus inclusion of piece vertices induces an injective and surjective map on component quotients; package its inverse from the unique corresponding piece component, not a chosen neighbouring piece.

This is a component correspondence and an incidence-graph isomorphism. There is generally **no canonical map from individual companion vertices to individual pieces**: one K can touch several pieces. Do not select a neighbour to manufacture a vertex-level quotient or a graph homomorphism onto the piece vertex set.

Without STAR, G3 still holds but some sites have two non-γ owners, and some non-γ old orbits have no Γ attachment. Then the general H_site contains companion–companion edges or isolated companions omitted by this reduction. H_piece built only from Single sites describes only Γ-linked interactions and does not describe all final curves. One must retain the general graph or explicitly restrict the scope; no unconditional H1 is proposed. With STAR and the full remaining selection, every represented companion is attached and independent non-Γ site interactions do not occur. Physical curves avoiding F are outside all these carriers.

### 6.3 Final locality, orbit decomposition and physical meaning

Toggling D and then A switches exactly full F, so the resulting configuration is F.switchConfiguration T. This equality is a new finite list/pointwise bridge, proved from the partition and tile involutivity, not supplied as a field. Commutation permits this D-first proof device regardless of the actual chronological order.

For a piece component κ, let B_κ be all intervals in its Γ pieces together with all intervals of its incident companions. H1 and the base vertex decomposition identify this with D5b.3's `InteractionFibre`. **H2**: π_final and its inverse preserve B_κ; every final native class lies in exactly one such block. **H3**: final classes map **surjectively** to piece components and are bijective with the dependent sum, over κ, of native classes of the restricted final bijections on B_κ. Compose the existing `nativeToInteraction` and `interactionOrbitDecomposition` with H1 and the proved final-configuration bridge.

These are direct transfers after new H1, not additional geometric reconstruction proofs. The actual-curve interpretation then composes with the existing current reconstruction bijection and the automatically derived outside agreement of full toggles. It identifies final **affected curve identities**, with no origin/Born° label and no box-growth claim.

**H4 (isolated piece).** A piece with no Single-site incidence is one final native class, hence one affected final curve. No remaining factor moves any of its labels; its final restriction equals its one-cycle π_D restriction. Bijection excludes incoming mergers from outside. This special case does not generalise to connected components with attachments.

**H5.** The blocks partition interval identities and, through canonical endpoints and actual pairing, full-port/new-arc identities. They do not partition cell coordinates: a D cell's two new arcs can lie on two isolated pieces. The singleton shared-old split gives this smallest physical control. Geometric support remains a separately typed projection.

## 7. Precise hypotheses and theorem candidates

The following are proposed new theorems, all status `paper proof`, not existing declarations. Identifiers are review names. W = (T,F,h); γ:O_T. “Finite proof” describes the remaining formal task, not an additional hypothesis.

| ID / proposed theorem | Exact inputs beyond W | Conclusion / proof basis |
|---|---|---|
| A1 `old_arc_owner_physical` | a:OldArcInF T F | Physical old component of a is the reconstruction of o_A(a); α inverse and current class formula. |
| A2 `star_iff_arc_coverage` | γ | Entry-owner STAR iff actual-two-arc coverage; α and exhaustive two-arc theorem. |
| A3 `star_site_classification` | γ, STAR γ, x:F.CellIn | Self x exclusive-or Single x; classical two-case owner test. |
| A4 `no_marked_old_orbit_of_empty` | γ, F.cells=[] | False; existing empty current quotient. |
| G1 `self_gamma_preserved`, `self_non_gamma_rotation_unchanged` | γ, I; non-γ premise only for second | γ fibre preserved both ways; π_D I=π_T I off it. No STAR. |
| G2 `gamma_piece_full_orbit_bijection` | γ | Restricted piece quotient ≅ γ-only full intermediate classes; power projection and inverse invariance. No STAR. |
| G3 `self_native_decomposition` | γ | O_U_D ≅ GammaPiece γ ⊕ Companion γ. No STAR; unchanged non-γ rotations. |
| G4 `gamma_piece_order_independent` | γ, two duplicate-free D selections with exact membership | Equal successor restrictions and equivalent partitions, transported quotient bijection; end-family commutation. |
| G5 optional `gamma_piece_count_identity` | γ, a complete duplicate-free D order; j_D defined by the existing current join test at its actual prefixes | q=1+|D|−2j_D, hence aggregate j_D independent of order; existing ±1 law and intact non-γ classes. No STAR/topology. |
| C1 `companion_site_nonempty` | γ, STAR γ, K:Companion γ | ∃x:CompanionSite K; old quotient representative and STAR. |
| C2 `single_site_flanks_same_piece` | γ, x:SingleSite γ | π_D a_x=b_x and equal restricted classes. No global STAR. |
| C3 `companion_visit_rotation`, `companion_site_rotation` | γ, K; STAR for site rotation only | Visit bijection, inverse and one native orbit; under STAR transport to sites. |
| C4 `companion_attachment_routing` | γ, STAR γ, K, x:CompanionSite K | π_final a_x=out(k_x), π_final out(k_x)=b_σ(x), using actual repairing and independent flanks. |
| C5 `non_gamma_flanks_gamma` | γ, J, o(J)≠γ and opposite-old-owner=γ at both endpoint visits | Both L(J),R(J) γ-owned; STAR is sufficient, weaker local hypotheses preferable. |
| H1 `pieceSiteComponentBijection` | γ, STAR γ | Component bijection in §6.2; new bipartite finite-walk proof. |
| H2/H3 `finalToPieceComponent`, `pieceOrbitDecomposition` | γ, STAR γ | Surjection, both inverse restrictions and sum of within-block native quotients, after partition/configuration bridge. |
| H4 `isolated_piece_one_final_orbit` | γ, STAR γ, P:GammaPiece γ, no Single site incident to P | One final orbit in the piece, by no remaining support and existing orbit laws. |
| C6 optional `gammaReturnPermutation`, `gamma_return_rotation_factorisation` | γ, STAR γ | Ψ bijective, Ψ=π_D^γ∏θ_K with forward σ_K; new first-return/slot-complement proofs. |
| C7 optional `gammaReturnOrbitBijection` | γ, STAR γ | Ψ native quotient ≅ O_final; compress/expand one-or-two steps, independently of H_piece connectivity. |

No theorem has fields assuming its claimed invariance, same-piece conclusion, connectedness, physical equality or desired bijection. The minimal future library should prove G1/G2 before H1 and C2 before site incidence. STAR is not required by A1, G1–G4, or the local single-site lemma; retaining those weaker hypotheses improves reuse.

## 8. Finite versus geometric and dynamical dependencies

| Proposed result | Dependency class and evidence status |
|---|---|
| Entry orientation, actual arc bijection, universal routing, general block invariance/surjection | Direct existing results; `kernel verified previously`. |
| A1–A4, G1–G5, C1–C5 | Existing-result consequences requiring new finite/subtype/quotient/count proofs; `paper proof`. STAR is explicit only where listed; G5 is optional. |
| H1 and H2/H3 transfers | New finite incidence combinatorics plus γ/STAR, with existing D5b.3 locality; `paper proof`. |
| C6/C7 optional compressed rotation/orbits | New finite permutation and native-iterate arguments, with γ/STAR; `paper proof`. No planar premise. |
| Jordan inside/outside, same-side noninterleaving, geometric chord embedding | Requires additional planar/geometric topology package. Referee has a paper argument, not a Lean theorem; status `conjectural` as a proposed repository interface until embedding/side hypotheses are specified. |
| γ equals designated Γ_i; STAR for every selected LLRR lap; site order equals walker chronology; parity population/origin selection | LLRR-specific dynamics and eligibility data; `conjectural` for this library. Finite Truchet examples establish no reachability claim. |
| Attachment ⇒ same final curve | `false`; C1 in §9, even with STAR. |
| Final orbit ⇒ same attachment component | `paper proof` conditional on H1; general H_site version `kernel verified previously`. |
| Native final orbit ↔ actual affected final curve | `kernel verified previously`; outside agreement is derived for the specified toggles. |
| Whole companion support retention from attachment incidence alone | No such premise is justified; `conjectural` as a claim of guaranteed retention, and not authorised for D5b.4b. An actual all-intervals-in-one-final-orbit condition and support-transfer proof would be needed. |
| Attachment incidence forces strict box enlargement or diameter/bin promotion | `false` as an inference from incidence; geometry and threshold conditions are absent. D5a's independent finite geometry/arithmetic controls remain historical, not new certificates. |

No support/box enlargement or diameter-bin theorem is proved or assumed in this milestone. Incidence, block membership, final orbit membership and physical curve identity are four different levels. A later D5b.5 lower bound must use actual D3 support and exchanged-cell contributions; strict box enlargement, inclusive diameter increase and threshold crossing need separate statements.

## 9. Physical controls and counterexamples

### 9.1 Accepted physical controls with new paper readings

| Frame / marking | Previous kernel facts | New marked interpretation and status |
|---|---|---|
| Empty F | `no_current_native_orbit_of_empty`, D5b.3 `empty_no_components` | No γ exists; marked branch is uninhabited, not an extra isolated piece. `paper proof`. |
| Blank, F={(0,0)}, labels N=0,S=1, γ={0} (or {1}) | `SwitchExamples.singleton_blank_before/after`, D5b.1 blank in/out/flanks: old id, final (0 1) | STAR, D empty, one piece and one one-site companion; σ_K fixed, whole companion interval inserted. `paper proof`. |
| `sharedOld`, same singleton F, γ={0,1} | Old (0 1), final id; unequal actual arcs at one cell; fixed parallel S/R intervals | STAR, D=F, two isolated pieces, no companions, two final curves sharing the cell. Old π crosses the two eventual piece blocks, so earlier-stage invariance is false. `paper proof`. |
| Blank adjacent F={(0,0),(1,0)}, γ={0,3} | `adjacent_none_table`: old (0 3)(1)(2); final (0 1 3 2); D5b.1 table and `adjacent_empty_D` | STAR with two Single sites, D empty, one Γ piece, two **different** one-site companions {1},{2} with identical singleton incidence support. I₃ is a valid empty interval. `paper proof`. |
| Same adjacent frame, γ={1} or γ={2} | Same complete old table and entry coverage | STAR fails at the other cell. Classification is marking dependent. `paper proof`. |
| Separated controls | D5b.2 separated final classification; D5b.3 `orders_same_final_different_first_event` | Preserve the general H_site construction when STAR fails. Opposite orders can start with actual split versus actual join. The latter is `kernel verified previously`, not a STAR theorem. |

The blank adjacent case checks the proposed compressed rotation too: both companion rotations are fixed, hence both θ are identity and Ψ=(0 3), with one final native class after expansion. Same-coordinate actual arcs remain distinct throughout; no γ owner comparison collapses their identities.

### 9.2 C1: explicitly check STAR before using the counterexample

Use accepted `InteractionBlocksExamples.c1Old`, F=[(0,0),(0,1)], labels 0=N at origin, 1=S there, 2=E at (0,1), 3=W there. Existing C1 first returns, extracted S and the following tables have status `kernel verified previously`:

\[
\pi_T=(0\ 2)(1\ 3),\quad\tau_X=(0\ 1),\quad\tau_Y=(2\ 3),\quad
\pi_{\rm final}=(0\ 3)(1\ 2).
\]

Choose γ=[I₀]_T={0,2}. At X the two incoming owners are γ and K={1,3}; at Y they are also γ and K (`c1_site_labels`, `c1_old_orbits`). Therefore STAR holds, both sites are Single, D is empty, Γ has one piece and K has two site darts into that same piece. Choosing the other old class {1,3} also satisfies STAR, exchanging the two roles. There are no other old classes (`c1_two_old_and_final_orbits`).

This STAR derivation and H_piece reading have status `paper proof`; the accepted certificate explicitly excluded Γ/STAR, and no new predicate has been kernel proved now. Previously proved `c1_one_interaction_component` and `c1_two_actual_final_curves` certify one block and two actual final curves. Under the newly derived H_piece definition there is one hypergraph component as well. Thus **one final curve per H_piece component is false even under STAR**. The companion's site rotation is X↔Y and θ_K=(0 2); composing with π_D|γ=(0 2) gives Ψ=id, consistent with the two final classes. An interval of K is split between the two final cycles, rather than K necessarily being retained whole.

This is minimal in exchanged-cell count for the attachment-component failure under STAR: at one cell a marking is either a single γ visit with one companion, giving one joined cycle, or both visits γ, giving two isolated pieces with no attachment edges. Neither gives two curves in one H_piece component.

### 9.3 Two self-sites can join; a cut-only piece definition is wrong

Define a new paper control T*=toggle(c1Old,X), retaining the same full F and canonical interval labels by archived `termination_transport` and `segment_matching_transport`. These transport hypotheses hold because the change is inside F. From the accepted physical factor tables,

\[
\pi_{T*}=\pi_T\tau_X=(0\ 3\ 1\ 2),\qquad
\pi_D=\pi_{T*}\tau_X\tau_Y=\pi_T\tau_Y=(0\ 2\ 1\ 3).
\]

There is only one old orbit γ; both cells are Self, STAR holds and D=F. The final Γ-piece count is one. Processing X first gives the old C1 two cycles, a split; processing Y next joins them. Reversing the two self-sites likewise gives two cycles at the first stage and one at the last. This is the smallest number of self-sites allowing a self-site join (the first switch from a single old cycle is necessarily a split).

Status: `paper proof` from archived transport and C1 factors, additionally `finite calculation` reproduced in the ignored control script. It is not a new kernel certificate. Removing all four old local transition edges without reconnecting leaves four one-label runs, whereas π_D has one piece. Thus run count is not the piece count and “every old Self site splits” is `false`. Neither a processing convention nor an extra noncrossing premise is needed to define the actual pieces.

### 9.4 Minimal STAR failure and an orientation-sensitive new physical calculation

**Separated blank negative:** F={(0,0),(4,0)}, T=blank. Direct finite tracing gives first return to the same cell's old paired side after three surviving arcs at every port, and old successor id on the four entry labels. The four old classes each visit only one cell, so none can satisfy STAR. Termination is already `kernel verified previously` (`blank_terminates`); the new full old-table/STAR evaluation is `finite calculation`. Two cells are minimal: with one cell any represented old class owns at least one of its two entries and hence satisfies STAR.

**Three-site direction test:** take F=[(0,0),(0,1),(0,2)] and T=blank toggled at {(-1,0),(-1,1),(1,1),(1,2)}. Label entries in cell order, N/S, E/W, N/S respectively by 0–5. A direct physical first-return calculation gives:

| Port | First return | Surviving arc count |
|---|---|---:|
| (0,0,N) | (0,1,S) | 0 |
| (0,0,E) | (0,2,N) | 7 |
| (0,0,S) | (0,2,W) | 7 |
| (0,0,W) | (0,1,W) | 2 |
| (0,1,N) | (0,2,S) | 0 |
| (0,1,E) | (0,2,E) | 2 |
| (0,1,S) | (0,0,N) | 0 |
| (0,1,W) | (0,0,W) | 2 |
| (0,2,N) | (0,0,E) | 7 |
| (0,2,E) | (0,1,E) | 2 |
| (0,2,S) | (0,1,N) | 0 |
| (0,2,W) | (0,0,S) | 7 |

The tracer checks no earlier F hit, reverse matching, distinct endpoints and entry/exit flips. It obtains

\[
\pi_T=(0\ 4\ 2)(1\ 3\ 5),\qquad
\pi_{\rm final}=(0\ 3)(1\ 4)(2\ 5).
\]

With γ={0,4,2}, K={1,3,5}, STAR holds, D is empty and all three sites belong to the same K. Its forward site rotation is cell 0→1→2→0. θ_K=(0 2 4), inverse to the old γ rotation; Ψ=id has three classes. Replacing σ_K by its inverse instead would give θ=(0 4 2), with a single Γ three-cycle after composition, contradicting the actual successor table. With the other old marking the role/direction reverses consistently. This is a minimum-size site rotation that distinguishes σ from σ⁻¹.

All claims about this new physical frame have status `finite calculation`; it is not a new kernel proof of termination, extraction or three actual curves. A future physical certificate must prove its twelve first returns, derive termination and S, and then invoke the old reconstruction theorem. No LLRR-lap realisation is claimed.

The calculations were executed only in `.lake/phase3_D5b4a/finite_controls.py` and `finite_controls.json`. They reproduce the previously accepted singleton, adjacent and C1 tables before checking new markings, restrictions and attachment formulas. The six-label frame was found in a finite search among toggles at (-1,y),(1,y), y=0,1,2; the explicit successful configuration and all return data above make its verification independent of that search. No reference simulation or Lean implementation was run.

### 9.5 A companion interval can connect different Γ pieces

Use the same three-cell F and off-F tile changes as §9.4, but additionally toggle (0,1) and (0,2) in the old configuration. The first-return matching and lengths are unchanged because only F tiles changed. Direct finite tracing reproduces the same twelve returns and obtains

\[
\pi_T=(0\ 4\ 1\ 3)(2\ 5),\qquad
\gamma=\{0,4,1,3\},\quad K=\{2,5\},\quad D=\{(0,0)\}.
\]

Both remaining cells are Single, so STAR holds. Toggling D yields pieces P₀={0,3}, P₁={1,4}, with K intact. K's site rotation exchanges the sites (0,1) and (0,2). Its interval J=out(k_(0,1))=I₅ has L(J)=I₃ in P₀ and R(J)=I₁ in P₁. Thus the assertion that **both flanks of every companion interval** belong to one piece is false. The in/out γ pair at each individual site still belongs to its own piece, exactly as C2 states.

H_piece has two piece vertices and one companion hyperedge with a site incidence at each. Its incidence graph is P₀–K–P₁. The full final table is [3,4,0,5,2,1], one six-cycle (0 3 5 1 4 2). This is a positive control for the non-unary component reduction and for slot rotation θ_K=(3 4). It is minimal for this particular two-piece/two-site companion mechanism: one Self site and two different companion sites require three cells.

Status: `finite calculation`, using the explicit tile configuration and same return table; the interpretation also has a `paper proof` via matching transport and physical local factors. No new kernel certificate or LLRR claim is made. The complete trace/table/marking calculation is retained in ignored `.lake/phase3_D5b4a/two_piece_flank_control.json`.

## 10. Rejected formulations, open issues and review boundary

| Claim / issue | Status | Smallest control or exact missing information |
|---|---|---|
| Termination or one H_site block implies STAR | `false` | Separated blank h does not give any covering γ. Blank adjacent with marking γ={1} has a connected full-selection old-base H_site but fails STAR at the other cell: its site edges connect {1}–{0,3}–{2}. |
| Every Self switch splits; q=1+|D| universally | `false` | Two-self-site T* above: split then join, q=1 rather than 3. The final piece partition is order independent. |
| Cut-only runs are Γ pieces | `false` | Same T*: four runs, one repaired piece. Actual D connections are indispensable. |
| Same old owner means same actual arc | `false` | Singleton shared-old: two distinct arcs on one γ. |
| Both flanks of a companion interval must be on one piece | `false` | §9.5's three-cell STAR control has L(I₅) in {0,3} and R(I₅) in {1,4}. The same-piece theorem concerns in/out at each **site**. |
| Both neighbouring γ intervals at a Single site are fixed by all D end factors | `false` | In §9.5 b_(0,1)=I₀ ends at the Self site (0,0), whose end factor moves it. The valid proof uses only the fixed incoming a_x. |
| A companion or a connected attachment component is one final curve | `false` | C1 with explicitly checked STAR, two sites and two final curves. |
| Unordered H_piece determines the directed reconstruction | `false` as information claim | It omits σ_K, within-piece rotations and interval slots. The three-site direction mutation changes cycle count while leaving incidence support unchanged. |
| One can canonically send each companion vertex to a piece | `conjectural`; not needed/adopted | A hyperedge may have multiple piece neighbours; use the incidence graph and component bijection instead. |
| H_piece blocks persist before completing D | `false` | Singleton shared-old old two-cycle crosses two isolated post-D piece blocks. General old-base H_site remains available for all-prefix invariance. |
| Blocks partition physical cells | `false` | Same singleton split, two distinct final arcs/curves share the exchanged cell. |
| H_piece captures all interactions without STAR | `false` | Separated blank, mark one class: the other cell has only non-γ visits and non-Γ interactions. |
| Same-side chords cannot interleave in a quarter-arc embedding | `conjectural` repository interface | Referee's Ω/Jordan paper argument requires an embedding, complementary sides and disjoint chord interiors absent from the current finite APIs. Not a D5b.4b prerequisite. |
| Abstract old cyclic-chord noncrossing iff q=|D|+1 | `conjectural` future finite interface | Requires a separately defined cyclic alternation/noncrossing predicate and its finite transposition lemma. It must not be replaced by assuming all physical chords lie on one side. Not needed for core N8–N10. |
| The selected γ is the manuscript's Γ_i and companions obey the lap's parity/eligibility law | `conjectural` library claim | A dynamical state/marked traversal and exchange-selection bridge is missing. |

No mathematical obstruction was found to the narrowly stated marked-Γ finite construction, conditional on explicit STAR for the hypergraph reduction. The missing dynamical selector and topology package remain external obligations. Review should approve the precise restriction, directed site/slot rotation and component-surjection reading before implementation. In particular, do not authorise a piece permutation based only on incidence sets, a hypergraph/final-curve bijection, noncrossing by default, or guaranteed geometric/bin growth.

## 11. Verification and preservation

Preflight matched branch `phase3-D5-attachments-spec`, HEAD `e6121550c13ce1729e5210407831416f4d57f4ba`, all 871 committed blobs, accepted report/source/output hashes and unchanged tracked/staged diffs. All **1,247** existing non-ignored files (871 tracked plus 376 approved untracked) were frozen by SHA-256 in ignored `.lake/phase3_D5b4a/preflight.json`. Previous Phase III files are intentionally untracked; a clean status was not required.

Fresh non-overwriting verification used the unchanged current entry point:

```sh
sh scripts/verify_phase3.sh --out .lake/phase3_D5b3/D5b4a_preflight_audit
```

The existing verifier permits isolated output under `.lake/phase3_D5b3`; this new destination respects its restriction without editing it. All **18** audit commands and the separate **59** archived read-only commands passed. Root and Phase III aggregate builds passed, as did individual compiles, exact named/generated types, transitive kernel dependencies, proof/axiom scans and whitespace checks. No historical writer wrapper was invoked.

| Inventory | Preserved result |
|---|---:|
| Original A–C2 theorem signatures / records | 738 / 1,552 |
| Frozen Phase II records | 2,114 |
| D5b.1 / .2 / .3 records | 78 / 90 / 233 |
| Full Phase III named declarations / theorems / records | 297 / 195 / 401 |
| Combined project kernel records | 2,515 |
| External Lake packages | 0 |

Fresh exact statement, all-constant and kernel outputs match the accepted D5b.3 evidence byte-for-byte; the original two A–C2 outputs also match byte-for-byte. The trust boundary remains `propext`, `Classical.choice`, `Quot.sound`. D5b.4a adds **zero** Lean declarations. The fresh audit summary SHA-256 is `4bc95ef341a6d3d974b141c4739c40b1af6217e42b833b1fd18aae632b1fd04a`.

| Immutable tag | Annotated object | Target |
|---|---|---|
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |

The index SHA-256 remains `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4`. Final checks recompare all 1,247 existing hashes, committed blobs, both tags, branch/HEAD/index, six protected reference hashes and tracked/staged diffs. The only non-ignored additions are this specification and `phase3_D5b4a_implementation_plan.md`; addition-equivalent Git whitespace checks pass without staging. The ignored completion record is `.lake/phase3_D5b4a/completion_checks.json`.

Both protected trees were accessed strictly read-only, with no command executed there and no generated cache or Git operation there. Lean sources, verifiers, prior documentation, historical evidence and manifests are unchanged. No staging, commit, tag, merge, rebase or push occurs. **Stop after D5b.4a for mathematical review; no D5b.4b or D5b.5 work is authorised by this completion.**
