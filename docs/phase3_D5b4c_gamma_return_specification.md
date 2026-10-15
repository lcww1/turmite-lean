# D5b.4c-a — Γ first-positive-return compression

2026-10-14. Mathematical specification for independent review. D5b.4b G1–G5 is approved. This checkpoint adds **no Lean declarations**. Definitions and new proofs below have status **paper proof**; executable controls have status **finite calculation**. D5b.4c-b implementation and D5b.5 geometry require separate authorisation.

## 1. Decision, provenance and evidence boundary

No mathematical obstruction was found to the specified compression. The independent physical return map is bijective, its forward factorisation has the reviewed order, and its native quotient is canonically bijective with full final native classes. The proofs require no additional termination, planarity, companion-retention or dynamical assumption. The central result is

\[
\boxed{\Psi=\delta\circ\Theta,\quad
\Theta=\prod_{K:\operatorname{Companion}\gamma}\theta_K,\quad
\delta=\pi_D^\gamma.}
\]

The product acts **first**. The return map is defined directly from the actual final successor before this equality is derived. A bijection between compressed native classes and final affected curves is proposed; the existing map from those curves to attachment components remains a surjection and can fail to be injective.

Reviewed inputs are the unchanged [D5b.4a specification](phase3_D5b4a_gamma_star_specification.md), [D5b.4a plan](phase3_D5b4a_implementation_plan.md), [D5b.4b report](phase3_D5b4b_report.md), accepted sources and exact inventories. Historical D5b.4a evidence labels are not edited. Its optional C6/C7 proposals become the new proof obligations here; D5b.4b established the required ownership, restriction, incidence, routing and block facts.

| Status | Meaning here |
|---|---|
| **previously kernel verified** | An accepted declaration/type and dependency record, reproduced by the fresh audit |
| **paper proof** | A definition or rigorous new argument in this document; no corresponding new Lean certificate |
| **finite calculation** | Reproducible Python calculation from certified tables or an explicitly identified paper table; no new kernel theorem |
| **open** | A separately scoped question or interface requiring further review |
| **false** | A rejected assertion with the stated counterexample |

## 2. Exact frame and physical direction

Fix the existing parameters, without a selector for γ:

```text
T : Configuration
F : ExchangedCells
h : SegmentExtraction.Terminates T F
γ : Phase3.MarkedOldOrbit T F h
star : Phase3.Star T F h γ
```

`ExchangedCells` supplies the finite duplicate-free list. Define the following abbreviations **for this specification**, not new Lean declarations:

\[
\begin{aligned}
\mathcal I&=\operatorname{Phase2.Interval}(T,F,h),\qquad o(J)=\operatorname{ownerOld}(T,F,h,J),\\
G&=\operatorname{GammaInterval}(T,F,h,\gamma)=\{J:\mathcal I\mid o(J)=\gamma\},\\
V&=F.\operatorname{switchConfiguration}T,\quad
f=\operatorname{currentSuccessor}(T,F,h,V),\quad
f^{-1}=\operatorname{currentPredecessor}(T,F,h,V),\\
U_D&=\operatorname{selfConfiguration}(T,F,h,\gamma),\quad
\delta=\operatorname{gammaRestriction}(T,F,h,\gamma),\\
O_f&=\operatorname{CurrentIntervalOrbitClass}(T,F,h,V).
\end{aligned}
\]

For an untyped interval, write `Γ(J)` for `o(J)=γ`, and `N(J)` for its negation. For `I:G`, write `|I|=I.val`. A Single site is `x:SingleSite T F h γ`; its canonical visits are `g_x=gammaVisit x` and `k_x=companionVisit x`. Put

\[
a_x=\operatorname{gammaIncoming}x\in G,\quad
b_x=\operatorname{gammaOutgoing}x\in G,\quad
K_x=\operatorname{companionOf}x,\quad
\sigma_K=\operatorname{companionSiteRotation}(T,F,h,\gamma,star,K).
\]

The carrier is the **fixed full-F extracted S-edge carrier**. It includes empty surviving intervals and fixed points with parallel S/R edges. Entries are N/S at even cells and E/W at odd cells. The physical forward successor is `edge_S(R_V(intervalEnd J))`; on entry labels the full-port product is S∘R, while exit-start labels use the inverse full-port product R∘S. No arbitrary orientation or quotient of Q by S is introduced.

Composition is right-to-left, `(p ∘ q)(I)=p(q(I))`. Repository `Bijection.trans e q` has forward function `q.toFun ∘ e.toFun`. Thus the intended Lean packaging is **`companionSlotProduct.trans gammaRestriction`**, not the reverse.

### Previously kernel-verified dependencies

| Accepted declarations | Exact contribution |
|---|---|
| `intervalEntryBijection`, `intervalEntry_of_entry`, `incoming_old_end`, `incoming_old_of_end` | Canonical entry labels distinguish all intervals, including zero-length ones |
| `gamma_visit_cell`, `gamma_visit_owner`, `gamma_visit_unique`, `companion_visit_owner_ne`, `owner_old_end_visit` | Canonical physical roles and old ownership; local uniqueness |
| `self_gamma_preserved`, `self_gamma_inverse_preserved`, `gammaRestriction` | Actual forward/inverse restriction at U_D, established without STAR |
| `single_site_successor`, `single_site_flanks_same_piece` | δ(a_x)=b_x and equality of the same-site Γ piece; no global STAR |
| `companionVisitRotation`, `companion_visit_one_orbit`, `companionVisitSiteBijection`, `companionSiteRotation`, `companion_site_rotation_visit` | Forward physical site rotation, actual inverse and typed visit/site transport; STAR for the site carrier transport |
| `companion_attachment_routing` | f(a_x)=out(k_x), f(out(k_x))=b_(σ_K x) |
| `star_non_gamma_flanks`, `final_flanking_predecessor`, `final_flanking_successor` | Γ ownership of both physical flanks of a non-γ interval and their actual final routing |
| `selected_successor_factorisation`, `site_factor_support`, `self_then_single_configuration` | The actual final configuration and all remaining Single end factors |
| `pieceSiteComponentBijection`, `piece_block_successor`, `piece_block_predecessor`, `piece_block_power`, `final_to_piece_surjective`, `pieceOrbitDecomposition` | Accepted independent attachment blocks and within-block final native classes |
| `currentIntervalOrbitReconstructionBijection`, `current_reconstruction_class`, `F.unchanged_off_set T` | Full final native classes correspond to actual affected curves; outside-F agreement is derived |

Exact accepted types are in [Phase3StatementChecks.txt](phase3_D5b4b_evidence/final/Phase3StatementChecks.txt), [Phase3AllConstantChecks.txt](phase3_D5b4b_evidence/final/Phase3AllConstantChecks.txt), and the [complete kernel audit](phase3_D5b4b_evidence/final/combined_kernel_audit.txt). Namespace-qualified names in the new theorem table are schematic future interfaces.

## 3. Attachment slots, without a piece quotient

Define `gammaSlot x := a_x`. This map and the following slot-carrier proofs require **no global STAR**.

The entry end of `|a_x|` is g_x, by `incoming_old_end`. If a_x=a_y, applying `intervalEnd` gives g_x=g_y. Applying cell projection and `gamma_visit_cell` yields x.val.val=y.val.val, hence x=y by subtype extensionality. This proves injectivity across all Single sites, not merely sites of one companion.

For K define

\[
A_K(I)\iff\exists x:\operatorname{CompanionSite}K,\ a_{x.val}=I,
\qquad \operatorname{CompanionSlot}K=\{I:G\mid A_K(I)\}.
\]

The map x↦⟨a_x,witness x⟩ is a bijection `CompanionSite K → CompanionSlot K`: it is injective by global slot injectivity and surjective by the **image predicate** defining the carrier. Its inverse is the uniquely determined site of a slot. Classical unique-preimage packaging is permitted; it does not select a starting visit or an arbitrary representative.

If A_K(I) and A_L(I), their site witnesses have the same a-label, hence the same physical site. The site's uniquely assigned companion gives K=L. Distinct companion slot carriers are disjoint even if their logical piece-incidence supports coincide.

The union of A_K is exactly the image of all Single sites. More precisely, for I:G with x=`(intervalEnd |I|).val.cell`,

\[
\bigl(\exists y:\operatorname{SingleSite}\gamma,\ a_y=I\bigr)
\iff\operatorname{SinglePredicate}\gamma\ x.
\]

For the reverse implication, the ending visit of |I| has owner γ, so `gamma_visit_unique` identifies it with g_x; `incoming_old_of_end` then recovers I=a_x. Conversely an a_x has end cell x. Furthermore a Γ label supplies **local** Γ coverage at its own end cell without STAR. The two old entry visits there therefore make the cell Self or Single; deciding the other owner's equality proves this local classification. Consequently a Γ label outside every Single slot ends at a Self cell, again without a global STAR premise.

Repeated sites on one Γ piece remain different a-labels. A zero-length interval still has a unique distinct entry/exit endpoint pair, so the same injectivity argument applies unchanged. **Occupied slots and moved points differ:** a one-site companion occupies a slot but its rotation is identity. The moved-point support of θ_K is contained in A_K and need not equal A_K.

## 4. Directed slot rotations and canonical product

Under explicit STAR use the already verified σ_K, including its `invFun`. Define an extended bijection of G by

\[
\theta_K(I)=\begin{cases}a_{\sigma_K(x)},&I=a_x,\ x:\operatorname{CompanionSite}K,\\ I,&\neg A_K(I),\end{cases}
\]

with inverse replacing σ_K by σ_K⁻¹. This is a definition on **interval slots**, not on Γ pieces. Uniqueness of the witness x proves representative independence. Equivalently, transport σ_K through `companionSlotBijection K`, then extend by identity on the complement.

σ_K and σ_K⁻¹ preserve their site carrier, so θ_K and its inverse preserve A_K. Every image of a slot is another slot of the same companion; the complement is fixed and cannot receive a slot. On A_K, the two inverse identities reduce to σ_K's two inverse laws and slot injectivity. Off A_K both maps are identity. This proves bijectivity before any return/factorisation theorem is used.

For K≠L, split I into A_K, A_L or neither. Disjointness excludes the both case. If I∈A_K, θ_L fixes both I and θ_K(I); similarly for L, and both fix the remaining case. Thus θ_Kθ_L=θ_Lθ_K, and the inverse factors commute as well. This is same-family disjoint-support commutation. There is no assertion that θ_K commutes with δ.

### Canonical enumeration and exact order

For a concrete finite representative, enumerate the canonical `singleSelection` sites in F-list order, map each typed Single site to `companionOf`, and retain only first occurrences of companion identities. Classical equality/duplicate removal is justified. Under STAR, `companion_site_nonempty` proves that this duplicate-free list contains every companion. A list of sites with multiplicities must **not** be used as a factor list: it would apply θ_K repeatedly.

For a duplicate-free complete companion list L define

\[
\Theta_{[]}={\rm id}_G,\qquad
\Theta_{K::L}=\theta_K\circ\Theta_L,
\qquad
\Theta_{K::L}^{-1}=\Theta_L^{-1}\circ\theta_K^{-1}.
\]

The first written factor acts last under this convention. Bijectivity follows by composition; the inverse reverses the syntactic list order. Any two duplicate-free complete lists are permutations of one another, and adjacent transpositions of distinct factors preserve the product. Therefore the resulting bijection is independent of enumeration. `companionSlotProduct` denotes the product using the canonical list, with a theorem equating it to every complete duplicate-free enumeration. No orbit representative or externally supplied numbering of companions is required.

Pointwise, Θ(a_x)=a_(σ_K x) for the unique K of x, and Θ(I)=I off all Single slots. These statements hold even when θ_K has fixed slots. If there are no companions, Θ is identity.

## 5. Independent physical first-positive-return bijection

### 5.1 Derived non-Γ neighbourhood property

For J∈N, the accepted flank ownership theorem gives Γ(L(J)) and Γ(R(J)). The physical laws give f(L(J))=J and f(J)=R(J). Applying the actual inverse of f to the first equality yields f⁻¹(J)=L(J). Hence

\[
\boxed{N(J)\Longrightarrow\Gamma(fJ)\ \land\ \Gamma(f^{-1}J).}
\tag{B}
\]

This conclusion is a **new paper corollary** of previously verified declarations, not a new kernel declaration. In particular no two consecutive non-γ labels occur in a final cycle. Every full final native class has a Γ representative: represent it by J; if J is Γ use it, otherwise fJ is Γ and belongs to the same class. Finite full-F carriers justify speaking about cycles, but no periodicity or stronger termination assumption is needed for this representative argument.

An abstract return lemma needs only an actual bijection f, a predicate Γ and property (B). Finiteness and a selected origin are unnecessary for its inverse and common-iterate proofs. The public geometric interfaces here retain exactly T,F,h,γ,STAR, which **derive** (B); they do not accept (B), return termination or orbit correspondence as unproved fields.

### 5.2 Physical definitions and positivity

For I:G set

\[
r(I)=\begin{cases}1,&\Gamma(f|I|),\\2,&N(f|I|),\end{cases}
\quad
|\Psi(I)|=f^{r(I)}|I|.
\]

Membership in G follows either by the tested predicate or by (B). The map refers only to old Γ ownership and the actual final successor. It does **not** refer to δ, θ, piece components, orbit representatives or desired reconstruction.

It is the first **positive** return: 1≤r≤2; when r=2, the one-step intermediate label is non-γ. A final fixed point returns at time one, never zero. Empty geometric length does not alter the positive permutation-step time.

Define independently

\[
r_-(I)=\begin{cases}1,&\Gamma(f^{-1}|I|),\\2,&N(f^{-1}|I|),\end{cases}
\quad
|\Psi_-(I)|=f^{-r_-(I)}|I|.
\]

This is the first positive number of **backward** steps, using repeated actual `currentPredecessor`; (B) proves its subtype membership.

If f|I| is Γ, put V=f|I|. Its immediate predecessor is |I|, so Ψ_-(Ψ I)=I. If J=f|I| is non-γ, put V=fJ. V's predecessor is J and its second predecessor is |I|, so the backward branch takes exactly two steps and again returns I. The analogous split on f⁻¹|I| proves Ψ(Ψ_- I)=I. This verifies both inverse laws without using factorisation. Package these maps as `gammaReturnPermutation : Bijection G G`.

## 6. Deriving the factorisation

Let I:G, and inspect its actual end cell. The local classification from §3 gives Self or Single.

If Self, I is outside all Single slots. Every remaining Single end factor fixes I, by the physical end-factor support. The accepted `self_then_single_configuration` and `selected_successor_factorisation` therefore give f|I|=|δ I|, which is γ-owned. Thus r(I)=1, Ψ(I)=δ I and Θ(I)=I. No claim about the end cell of δ I is required.

If Single, unique normalisation gives I=a_x. Its unique companion is K. The accepted first routing identity gives f|a_x|=out(k_x). This label has old owner K≠γ by `owner_old_outgoing` and `companion_visit_owner_ne`, so r(a_x)=2. The accepted second routing identity and same-site successor give

\[
\Psi(a_x)=b_{\sigma_K x}=\delta(a_{\sigma_K x})=\delta(\Theta(a_x)).
\]

These cases exhaust Γ labels. Subtype extensionality gives equality of forward maps. The already proved inverse laws imply equality of inverse maps as well; alternatively derive

\[
\Psi^{-1}=\Theta^{-1}\circ\delta^{-1}.
\]

The intended full `Bijection` equality is

```text
gammaReturnPermutation T F h γ star =
  (companionSlotProduct T F h γ star).trans (gammaRestriction T F h γ)
```

This factorisation determines traversal within the attachment blocks. Neither θ nor Ψ generally descends to a permutation of Γ pieces. The two-piece control below refutes such descent and refutes reversing the composition order. The three-site control refutes replacing σ by σ⁻¹.

## 7. Independent native orbits and canonical compression

### 7.1 Independent relation

Define Ψ powers by `power 0 I=I`, `power (n+1) I=Ψ(power n I)`. Prove the addition identity `power (m+n) I=power m (power n I)` from this recursion. Define

\[
I\sim_\Psi J\iff\exists m,n:\mathbb N,\ \Psi^m I=\Psi^n J.
\]

Reflexivity and symmetry are immediate. For transitivity, apply powers to the two common-iterate equalities and use the addition law and commutation of powers of the **same** map. This defines `gammaReturnSetoid`, `GammaReturnOrbitClass` and `gammaReturnClass`. Full final orbit equivalence and hypergraph connectivity do not occur in this definition or its equivalence proof.

### 7.2 Expansion and contraction of paths

For I:G define accumulated physical time

\[
\lambda(0,I)=0,\quad
\lambda(n+1,I)=\lambda(n,I)+r(\Psi^n I).
\]

Induction, the physical return definition and the full power-addition law give

\[
|\Psi^n I|=f^{\lambda(n,I)}|I|,\qquad n\le\lambda(n,I)\le2n.
\tag{E}
\]

This expands each compressed step to one or two actual steps. It gives the implication from compressed common iterates to full final common iterates.

For arbitrary J:ℐ define the canonical forward Γ normalisation

\[
c(J)=\begin{cases}\langle J,\Gamma(J)\rangle,&\Gamma(J),\\
\langle fJ,\Gamma(fJ)\rangle,&N(J).\end{cases}
\]

Membership is derived from (B), and c(|I|)=I. This uses the current representative's immediate forward step, not a chosen representative of a component or orbit. Direct inspection gives

\[
c(fJ)=\begin{cases}\Psi(cJ),&\Gamma(J),\\cJ,&N(J).\end{cases}
\tag{C}
\]

Consequently for every n,J there is m≤n with

\[
\Psi^m(cJ)=c(f^nJ).
\tag{P}
\]

Induct on n, increasing m by one when the current full label is Γ and by zero otherwise. The endpoint may be non-γ; c then advances it by one step. This handles common-iterate witnesses ending outside G rather than assuming that the meeting point was γ-owned.

If f^u|I|=f^v|J|, apply c and (P) from each Γ starting label to obtain common Ψ iterates. Together with (E), this proves

\[
\boxed{I\sim_\Psi J\iff |I|\sim_f|J|.}
\]

The same contraction proof for arbitrary starting labels shows that J∼_fK implies cJ∼_ΨcK. Neither a finite periodic-orbit representative nor a first-hit minimisation/termination field is needed.

### 7.3 Explicit quotient bijection and physical curves

Define quotient lifts

\[
\Phi([I]_\Psi)=[|I|]_f,\qquad
\mathcal C([J]_f)=[cJ]_\Psi.
\]

The first is well-defined by expansion; the second by contraction. On Γ representatives c(|I|)=I, so CΦ=id. On arbitrary J, |cJ| is J or fJ, whose full native class equals [J]_f, so ΦC=id. Quotient induction proves both inverse identities. These maps package `gammaReturnOrbitBijection` and expose both representative equations, including the non-γ backward-quotient normalisation.

Compose Φ with the accepted `currentIntervalOrbitReconstructionBijection T F h V (F.unchanged_off_set T)` to obtain `gammaReturnAffectedBijection`. Its representative formula is the actual physical identity

\[
\operatorname{reconstruct}_\Psi([I]_\Psi).val
=V.\operatorname{curveComponent}(F.\operatorname{global}(\operatorname{intervalEnd}|I|).val).
\]

Both inverse laws transfer by `Bijection.trans`. This is one compressed orbit per **affected final curve**, independently of attachment connectivity. It includes every final affected curve because every full class has a Γ representative. Unaffected curves avoiding F are excluded by the existing affected carrier, not collapsed into a default class.

## 8. Relationship to the already verified blocks

Define the Γ-side material of κ by

\[
G_\kappa=\{I:G\mid\operatorname{pieceBlock}(T,F,h,\gamma,star,|I|)=\kappa\}.
\]

`piece_block_power` and the physical one/two-step definition imply that Ψ preserves this fibre. The same conclusion for Ψ⁻¹ follows from the backward definition and `piece_block_predecessor`, or from the verified inverse law. These are transfers of accepted final block invariance after the new return construction, rather than a new geometry proof.

For Γ labels, the block is the piece component of `pieceOf I`, by the accepted intermediate representative and component formulas. θ_K also preserves these **components**: its two slot sites are on the same companion, so their pieces are adjacent by those actual witnesses. δ preserves each of its own native pieces. These observations are compatible with factorisation, but the primary Ψ block proof uses actual final routing.

The quotient map `gammaReturnToPieceComponent` lifts the Γ block assignment. The representative equations imply the commuting identity

\[
\operatorname{gammaReturnToPieceComponent}
=\operatorname{finalToPieceComponent}\circ\Phi.
\]

Surjectivity follows from the accepted final surjection and the new Φ bijection. Injectivity remains false in C1. Applying the same compression/normalisation maps inside a fixed block gives a bijection between Ψ native classes in G_κ and the accepted `PieceRestrictedOrbitClass κ`: c preserves the block because it advances by zero or one final steps. This is a fibre transfer of the new compression theorem, not an identification of the whole fibre with one orbit. It may be formalised in the last implementation gate if needed; it requires no reproof of H_piece or D5b.3's Sigma decomposition.

## 9. Proposed theorem interfaces and minimal hypotheses

Notation for this table: W means exactly T,F,h; all rows using γ quantify `γ : MarkedOldOrbit T F h`; G, f, δ, a, A_K and c are the carriers/maps above. `EqMaps p q` means equality of their `toFun` functions on the stated carrier. Types are **schematic future interfaces**, not compiled declarations. Existing facts are listed separately in §2. Every new row has status **paper proof**, including a corollary of a previously kernel-verified fact.

| Proposed name / type or defining carrier | Minimal extra hypotheses | Proof dependencies |
|---|---|---|
| `gamma_slot_end (x:SingleSite) : intervalEnd |a_x| = g_x` | γ, typed Single x; no STAR | `incoming_old_end` |
| `gammaIncoming_injective (x y:SingleSite) : a_x=a_y → x=y` | γ; no STAR | Entry end, `gamma_visit_cell`, subtype extensionality |
| `CompanionSlot K := {I:G // ∃ x:CompanionSite K, a_x=I}` | γ, K; no STAR | Image carrier definition |
| `companionSlotBijection K : Bijection (CompanionSite K) (CompanionSlot K)` | γ, K; no STAR | Slot injectivity and image witness |
| `companion_slot_disjoint (K L:Companion) : K≠L → ∀ I:G, A_K I → ¬ A_L I` | γ; no STAR | Unique physical site and companion |
| `gamma_single_slot_iff (I:G) : (∃x:SingleSite, a_x=I) ↔ SinglePredicate (endCell |I|)` | γ; no STAR | Γ end owner and `gamma_visit_unique` |
| `gamma_end_self_or_single (I:G) : SelfPredicate (endCell |I|) ∨ SinglePredicate (endCell |I|)` | γ; no STAR | Local Γ coverage from I and two-entry exhaustiveness |
| `gamma_off_slots_self (I:G) : (¬∃x:SingleSite, a_x=I) → SelfPredicate (endCell |I|)` | γ; no STAR | Local classification and slot iff |
| `companionSlotRotation star K : Bijection G G` | γ, explicit STAR, K | Slot bijection, **existing forward** σ_K, identity complement |
| `companion_slot_rotation_on star K (x:CompanionSite K) : θ_K(a_x)=a_(σ_K x)` | γ, STAR | Definition on unique slot |
| `companion_slot_rotation_inverse_on star K (x:CompanionSite K) : θ_K⁻¹(a_x)=a_(σ_K⁻¹ x)` | γ, STAR | Actual σ inverse |
| `companion_slot_rotation_off star K (I:G) : ¬A_K I → θ_K I=I` and inverse version | γ, STAR | Identity complement |
| `companion_slot_rotation_left_inv/right_inv star K (I:G)` | γ, STAR | Slot/complement split and σ inverse laws |
| `companion_slot_rotation_preserves_slots star K (I:G) : A_K(θ_K I) ↔ A_K I` | γ, STAR | Slot image and inverse; complement fixed |
| `companion_slot_rotations_commute star K L : K≠L → EqMaps (θ_K∘θ_L) (θ_L∘θ_K)` | γ, STAR | Disjoint slot carriers, preserved carriers |
| `companionEnumeration star : List (Companion γ)`; Nodup and `∀K, K∈list` theorems | γ, STAR | Canonical all-Single enumeration, duplicate removal, `companion_site_nonempty` |
| `companionSlotProductFor star (L:List Companion) : Bijection G G` | γ, STAR; no Nodup/completeness needed to define a finite product | Actual bijection composition with specified order |
| `companion_slot_product_order star L L' : L.Perm L' → EqMaps Θ_L Θ_L'` | γ, STAR; pairwise factor commutation, valid also for duplicate lists | Commutation; equal K trivially commutes with itself |
| `companion_slot_product_complete star L : L.Nodup → (∀K,K∈L) → Θ_L = companionSlotProduct star` | γ, STAR, stated enumeration hypotheses | Complete Nodup lists are permutations |
| `companion_slot_product_on star K x : Θ(a_x)=a_(σ_K x)` and off-slot identity | γ, STAR; canonical complete product | Unique K and disjoint factors; exactly one occurrence |
| `final_non_gamma_neighbours star (J:ℐ) : N J → Γ(f J) ∧ Γ(f⁻¹ J)` | γ, STAR, non-γ premise | Accepted STAR flank ownership and actual f inverse |
| `final_orbit_meets_gamma star (O:O_f) : ∃ I:G, [|I|]_f=O` | γ, STAR | Quotient representative, preceding property |
| `gammaReturnTime (I:G) : Nat`; `gamma_return_time_bounds : 1≤r I ∧ r I≤2`; backward-time counterparts | γ; no STAR needed for the numerical ownership tests or their bounds | Direct final successor/predecessor ownership test; STAR enters subtype membership, not the Nat tests |
| `gammaReturnForward star (I:G) : G`; `gammaReturnBackward star (I:G) : G` | γ, STAR | Physical forward/backward tests and derived neighbour property |
| `gamma_return_first_positive star (I:G) : Γ(f^(r I)|I|) ∧ ∀k, 0<k → k<r I → N(f^k|I|)`; backward counterpart | γ, STAR | r=1/2 cases; no finite-period premise |
| `gamma_return_left_inv/right_inv star (I:G)`; `gammaReturnPermutation star : Bijection G G` | γ, STAR | Physical inverse identities, independent of θ/δ |
| `gamma_return_at_slot star K x : Ψ(a_x)=δ(a_(σ_K x))` | γ, STAR | Non-γ owner of out(k_x), two routing laws, δ(a_y)=b_y |
| `gamma_return_off_slots star I : (¬∃x,a_x=I) → Ψ I=δ I` | γ, STAR, off-slot premise | Self end cell, accepted actual Single product support |
| `gamma_return_rotation_factorisation star : gammaReturnPermutation star = (companionSlotProduct star).trans δ` | γ, STAR | Exhaustive local cases; both bijections independently verified |
| `gamma_return_inverse_factorisation star : EqMaps Ψ⁻¹ (Θ⁻¹∘δ⁻¹)` | γ, STAR | Inverse uniqueness, correct reverse order |
| `gammaReturnPower star`; zero/successor/addition theorems | γ, STAR; I:G, m,n:Nat | Recursion on the physical return permutation |
| `GammaReturnOrbit star I J := ∃m n, Ψ^m I=Ψ^n J`; refl/symm/trans, `gammaReturnSetoid`, `GammaReturnOrbitClass` | γ, STAR | Powers only; **no** final orbit or graph in relation definition |
| `gammaReturnElapsed star n I`; `gamma_return_power_expansion star n I : |Ψ^n I|=f^(λ n I)|I|` with n≤λ≤2n | γ, STAR; n:Nat, I:G | Physical return rule and full power addition |
| `gammaNormalize star (J:ℐ) : G`; `gamma_normalize_gamma star I : c(|I|)=I` | γ, STAR | J or fJ, derived Γ membership |
| `gamma_normalize_step star J : c(fJ) = if Γ J then Ψ(cJ) else cJ` | γ, STAR | Independent return definition and no consecutive non-γ labels |
| `gamma_full_power_contraction star n J : ∃m≤n, Ψ^m(cJ)=c(f^nJ)` | γ, STAR | Normalisation-step induction |
| `gamma_return_native_iff_final star (I J:G) : GammaReturnOrbit star I J ↔ CurrentIntervalOrbit W V |I| |J|` | γ, STAR | Expansion and contraction, including non-γ meeting points |
| `gamma_normalize_respects_final star (J K:ℐ) : J∼_fK → cJ∼_ΨcK` | γ, STAR, native premise | Common-iterate contraction from arbitrary starts |
| `gammaReturnOrbitBijection star : Bijection (GammaReturnOrbitClass star) O_f`; both inverse and representative theorems | γ, STAR | Independent quotients; inclusion lift and c lift |
| `gammaReturnAffectedBijection star : Bijection (GammaReturnOrbitClass star) (F.AffectedComponents V)`; physical representative equation | γ, STAR | New Φ composed with accepted reconstruction and derived outside-F agreement |
| `gamma_return_block_invariant star I : pieceBlock |Ψ I|=pieceBlock |I|`; inverse counterpart | γ, STAR | Accepted final block powers / predecessors, physical return |
| `gammaReturnToPieceComponent star`; commuting diagram and surjectivity | γ, STAR | Φ and accepted final map; no injectivity claim |
| Optional `gammaReturnBlockOrbitBijection star κ` between independent Ψ fibre quotient on G_κ and existing `PieceRestrictedOrbitClass κ` | γ, STAR, κ:PieceComponent; no connectedness/unique-curve assumption | New compression with block-preserving normalisation; existing fibre-native bridge |

The optional fibre transfer is a mathematical consequence, not a prerequisite for the core quotient bijection. No row assumes a theorem's desired correspondence as input data. A private abstract return helper, if useful, may quantify a bijection and predicate with explicit property (B), but the geometric instantiation must prove that property from STAR; this is abstraction, not a strengthened geometric assumption.

## 10. Mandatory physical examples and adversarial controls

All interval indices below are the **accepted entry-end labels**. New Ψ/θ evaluations and mutations are paper proofs and finite calculations; they are not retrospectively called kernel verified. The ignored calculation script checks both inverse formulas and the independent final-return/factorisation computations.

| Frame | Previously kernel verified | New return / slot calculation |
|---|---|---|
| Empty F | `empty_no_marking` | No γ exists, so no instance is manufactured |
| Blank singleton, γ={0} | Old id, final (0 1), Single and STAR, one fixed companion site rotation | δ=id, θ=id despite its occupied slot; Ψ fixes 0 after **two** steps 0→1→0; other marking is symmetric |
| Shared-old singleton, γ={0,1} | Old (0 1), Self-only final id, no companions, two isolated pieces, parallel intervals and two distinct curves through one cell | Θ=id, Ψ=δ=id on both labels, **one** step each, two compressed classes; empty product does not erase the split |
| Blank adjacent cells, γ={0,3} | Old (0 3)(1)(2), full final (0 1 3 2), I₃ empty, two distinct companions with identical piece incidence support | Companion slots are {0} and {3}, disjoint; each θ is id; Ψ=(0 3), two steps from each label, one compressed/final class |
| Marked C1, γ={0,2} | Explicit `c1_star`, δ=(0 2), σ_K exchanges X,Y, final (0 3)(1 2), one component and two actual final curves | θ_K=(0 2), Ψ=δθ=id; 0→3→0 and 2→1→2, two fixed compressed classes mapping to one hypergraph component |
| Three-site frame, γ={0,2,4} | All twelve physical first returns, termination/extracted matching, δ=(0 4 2), forward site order 0→1→2→0, final (0 3)(1 4)(2 5), three actual final curves | θ=(0 2 4), Ψ=id, three classes with two-step returns. Substituting σ⁻¹ yields δθ⁻¹=(0 2 4), **one** class, inconsistent with physical routing |
| Two-piece flanking frame, γ={0,1,3,4} | Actual transported extraction, STAR, D={cell 0}, δ=(0 3)(1 4), sites Y,Z have slots 3,4, two distinct Γ pieces, companion I₅ has flanks I₃ and I₁ | θ=(3 4), Ψ=(0 3 1 4). Returns: 0→3, 1→4, 3→5→1, 4→2→0. Correct full final table [3,4,0,5,2,1] is a **new finite calculation** from certified S and actual tile pairings; one compressed class |

The last frame's full final table and new return count were not separate D5b.4b kernel declarations. Here they are independently evaluated as S∘R_V on the twelve-port matching certified by `two_piece_extracted_matching` and the actual `Tile.mate` tables. This preserves the distinction between the certified flanking frame and a newly calculated complete final table. Its forward site swap follows from the two physical K labels {2,5} and their accepted old rotation.

### Explicit rejected alternatives

1. **Wrong factor order:** in the two-piece frame, δΘ(0)=3, whereas Θδ(0)=4. The physical one-step return at the Self-ended label I₀ is I₃. The reverse product has cycle (0 4 1 3), so merely comparing orbit counts would miss the error.
2. **A slot rotation descends to pieces:** I₀ and I₃ lie in the same piece {0,3}, but Θ sends them to I₀ and I₄, lying in different pieces. Ψ sends them to I₃ and I₁, also in different pieces. Neither map preserves that piece equivalence relation.
3. **Replace σ by σ⁻¹:** the three-site frame changes Ψ from three fixed classes to one three-cycle. One-site and two-site controls alone cannot detect this direction mutation.
4. **Identify hyperedges by incidence support:** adjacent companions K₁={1}, K₂={2} have identical piece supports but distinct slot carriers. Deduplicating by piece support loses a real companion identity; a canonical companion enumeration must use old quotient identities.
5. **Identify occupied slots with moved points:** the one-site rotations are identity but have nonempty carriers. A moved-point-only enumeration is not an enumeration of companion incidence data.
6. **One compressed orbit per attachment component:** C1 has two; the two physically distinct affected curves are already kernel certified.
7. **Always return in one step / infer STAR from h:** blank singleton needs two steps. Adjacent negative markings and the accepted STAR-negative control forbid deriving STAR from termination. Without STAR, a final component can remain purely non-γ, so (B) must not be presumed.
8. **Both flanks of every companion interval share a piece:** I₅ in the two-piece frame refutes this. The valid theorem concerns a_x,b_x at the same site. No new hypothesis repairing this false stronger statement is adopted.

The optional two-Self-site split-then-join variant remains **paper proof / finite calculation**. Its all-γ Ψ reduces to the actual D restriction, with one four-cycle (0 2 1 3); it is not a prerequisite and has no new physical kernel certificate. Cyclic-chord topology, LLRR realisability and box/bin growth remain **open** separate interfaces. No claim of whole-companion geometric retention follows from this compression; C1 splits K's two intervals between different final curves.

## 11. Verification, exact commands and preservation

Preflight confirmed branch `phase3-D5-attachments-spec`, HEAD `e6121550c13ce1729e5210407831416f4d57f4ba`, an unchanged index and empty tracked/staged diffs. It compared all 871 committed blobs, accepted D5b.4b source/verifier/report/crosswalk hashes, all five gate and final output manifests, the approved D5b.4a documents and six protected reference hashes. All **1,885** accepted non-ignored files (871 tracked plus 1,014 authorised untracked) were frozen into a fresh ignored baseline.

Exact new run locations:

```text
.lake/phase3_D5b4c_a/20261014T223135Z/baseline_manifest.json
.lake/phase3_D5b4b/D5b4c_a_20261014T223135Z/
.lake/phase3_D5b4c_a/20261014T223135Z/verification_comparison.json
.lake/phase3_D5b4c_a/20261014T223135Z/finite_controls.py
.lake/phase3_D5b4c_a/20261014T223135Z/finite_controls.json
.lake/phase3_D5b4c_a/20261014T223135Z/completion_checks.json
```

The current unchanged verifier confines ignored destinations to its existing `.lake/phase3_D5b4b` root. Using a new D5b.4c-a subdirectory there respects that restriction without editing the wrapper or verifier. The actual fresh verification command was:

```sh
sh scripts/verify_phase3.sh --gate G5 \
  --out .lake/phase3_D5b4b/D5b4c_a_20261014T223135Z \
  --prior docs/phase3_D5b4b_evidence/final
```

It passed all **24 main commands and 59 independent archived read-only commands**. These include `lake build TurmiteLean.Phase3.All`, `lake build`, individual module compiles, exact named/generated declaration probes, `lake env lean scripts/phase3/KernelAudit.lean`, and the archived read-only audit:

```sh
python3 docs/phase2_closure_evidence/audit_archive.py --root . \
  --out .lake/phase3_D5b4b/D5b4c_a_20261014T223135Z/archive_readonly
python3 .lake/phase3_D5b4c_a/20261014T223135Z/finite_controls.py
git --no-optional-locks diff --no-index --check /dev/null docs/phase3_D5b4c_gamma_return_specification.md
git --no-optional-locks diff --no-index --check /dev/null docs/phase3_D5b4c_implementation_plan.md
```

The final two commands are addition-equivalent checks, with no staging; both returned 1 because the new file differs from `/dev/null`, with empty whitespace diagnostics. That is the accepted no-index addition outcome, not a whitespace failure. Their completion results and both deliverable SHA-256 values are in the ignored completion record. Fresh Phase III named/generated type outputs, combined kernel output, new D5b.4b statement outputs and the original/Phase II statement probes are **byte-identical** to the approved final evidence. No historical writer wrapper is run.

| Inventory / trust item | Unchanged result |
|---|---:|
| Phase III named declarations / theorems / records | 747 / 490 / 977 |
| Combined project kernel records | 3,091 |
| Original A–C2 signatures / dependency records | 738 / 1,552 |
| Frozen Phase II records | 2,114 |
| New Lean declarations in this checkpoint | 0 |
| External Lake packages | 0 |

Permitted foundations remain `propext`, `Classical.choice`, `Quot.sound`. Exact commands and output hashes for every audit subprocess are in the fresh summary and its output manifest.

| Record | SHA-256 |
|---|---|
| Fresh baseline manifest | `e2e4bba4013e6005cf5de3f8ddfc2781595ec9ddce0a351a902b039542e8a5d1` |
| Fresh verification summary | `cfcb268b189bb4349c53642ce98439c6cd96731d1874cd3959dcf63592354ef7` |
| Accepted D5b.4b report, preserved | `cd9c1662ef9a1511a6d8df2c0c0d8e04c53fe405dce05dfb8ec6c01c782b506d` |
| Finite-control script | `33ac358211b52dddcec5a390edff93bd7bdfbb55a0c4d914b5251db9de3003c4` |
| Finite-control calculation output | `e94227c5243978d8e4a39b3e85899553d2a3cfa5b0b822086eb0747ef2eef150` |
| Index, preserved | `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4` |

| Immutable annotated tag | Preserved tag object | Preserved target |
|---|---|---|
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |

Final completion checks recompare all 1,885 accepted hashes, committed blobs, all accepted audit output manifests, the fresh source snapshot, branch/HEAD/index/tags and six protected reference hashes. The only non-ignored additions are this specification and its implementation plan. Existing Lean sources, `Phase3/All.lean`, all verifiers, accepted reports/documents/evidence, manuscripts and simulation code remain unchanged. Both reference trees were used strictly read-only; no commands with write effects were run there. No stage, commit, tag, merge, rebase, cleanup or push occurs.

## 12. Review decision and boundary

Review should approve or correct the slot carrier, the identity-on-complement extension, canonical deduplicated companion product, independently physical forward/backward return definitions, order δ∘Θ, common-iterate compression proof and component commuting diagram. The proof route supplies every inverse and subtype obligation without adding stronger hypotheses or encoding final orbit equivalence into the native Ψ relation.

No new proposition in this specification is claimed kernel verified. The seven mandatory frames distinguish accepted physical facts from new return calculations; the extra two-Self-site variant remains optional and uncertified. The recommended subsequent four gates are detailed in [the implementation plan](phase3_D5b4c_implementation_plan.md).

**Mandatory stop:** this is D5b.4c-a only. Return the two Markdown files for mathematical review. Do not implement D5b.4c-b, create a new mathematical Lean module or declaration, change an import/verifier, or begin D5b.5 geometry. Ignored probes generated by the unchanged baseline verifier contain checks of accepted declarations only.
