Simultaneous run constraints q_H(δ) = 0: finite algebra, zero-forcing conditions and surviving changes
(m6-simultaneous-run-constraints)
======================================================================================================

**Status.** PAPER-ONLY: nothing was compiled, run or evaluated. Verdict (§8), mixed. **C**: on the classes A,
B and C the run system Z_r is exactly a finite system of quadratic equations over F₂; the first unsupported
implication is "δ ∈ C_r and Z_r(δ) ⟹ δ = 0" at the odd base return of a collision pair. **A**, conditional:
structural zero-forcing theorems and the bridge to `OddBlankReturnDataInjective`
(ReturnDataInjectivity.lean:47), whose hypothesis is known at no actual return. **B**: survivors exist at
level (i); at level (ii) only as theorems with unverified hypotheses (a parity-counting existence theorem, an
exact single-pair criterion), nonvacuity open. **D**: two points of the planar-enclosure report and three
claims of the sealed sketch (Provenance). Labels: KERNEL-CHECKED (a declaration at 89e3e888, cited `name`
(File.lean:N)); EARLIER PAPER CLAIM; PAPER DEDUCTION (new, complete, uncompiled); CONDITIONAL; CONJECTURE;
UNSUCCESSFUL APPROACH; OPEN. Levels (i)–(iv) are the commission's (item 6). The commission's notation and the
Lean names are used unchanged; the further symbols (ς, [q], κ_i, Free_r, Up_r, Line_r, Rep_A, δ_a, ℓ_K,
μ_{KK′}, ψ_H, rot_H, Λ_r, Ω, ξ, ζ) are fixed where they first occur and carry no other meaning in the three
reports quoted. Two cautions: A_r, B_r, C_r are the commission's classes A, B, C at the return r, not the
half-edge sets A_k of docs/m6_collision_paper_report.md (quoted in correction (h) of the planar-enclosure
report), which do not occur here; and δ_a, the edge word of §3, is not the δ_1, δ_2 of the planar report's A.6
(its line 253: the values of δ on the two entry sides, written d₁, d₂ here, as in the commission).

## §1 The exact problem

Fix a return r: σ_r := `lapIter` (Transport.lean:57) r `blank` (Returns.lean:44), V_r := `visitedIter`
(Transport.lean:61) r blank `emptyVisited` (Returns.lean:51), λ_r := `historyParity`
(DecisionDomains.lean:269) blank `blank_blockAligned` (Returns.lean:46) r. σ_r and V_r are
reflection-invariant (`lapIter_reflect` (ReflectionLap.lean:128), `visitedIter_reflect`
(ReflectionLap.lean:132), `blank_reflInvariant` (ReflectionLap.lean:261), `emptyVisited_reflInvariant`
(ReflectionLap.lean:142)). ς is the repository's raw reflection: `reflectCell` (Reflection.lean:45) (x₁, x₂) ↦
(x₁, −1 − x₂), `reflectSide` (Reflection.lean:48) (north ↔ south), `reflectHalfEdge` (Reflection.lean:55); it
fixes no cell (`reflectCell_ne` (Reflection.lean:67)), exchanges the colours (`oddColour_reflect`
(Reflection.lean:105)) and reverses entry status (`isEntry_reflect` (Reflection.lean:144)). For δ : Labels: δ
∈ A_r iff `AdmissibleChange` (AdmissibleChange.lean:63) σ_r V_r δ; δ ∈ B_r iff δ ∈ A_r and δ (reflectHalfEdge
q) = δ q for all q; δ ∈ C_r iff δ ∈ B_r and δ q = 0 whenever `MeetsLine` (AxisIncidence.lean:48) (tiling σ_r)
q. Z_r(δ): `columnChangeParity` (ChangeParityCount.lean:62) σ_r δ j y₀ L = 0 for every `MaximalColumnRun`
(VisitFluxRuns.lean:178) V_r j y₀ L, and `rowChangeParity` (ChangeParityCount.lean:66) σ_r δ x₀ y L = 0 for
every `MaximalRowRun` (VisitFluxRuns.lean:183) V_r x₀ y L. [q] is the component of q in `tiling`
(Symbols.lean:37) σ_r (`CurveConnected` (TilingConnectivity.lean:17) is an equivalence, `curve_equivalence`
(TilingConnectivity.lean:18)); ςK := [ς q] for q ∈ K (`connected_reflect` (Reflection.lean:219)); κ_i(x) :=
[⟨x, (entryPair (oddColour x)).i⟩] (`entryPair` (Symbols.lean:84), `oddColour` (TruchetTiles.lean:48)). The
two entry sides lie on different arcs (`entryPair_different_arcs` (Symbols.lean:113)), so κ₁(x), κ₂(x) are the
components of the two arcs of x, possibly equal; d_i(x) is δ on the i-th entry side.

*What the reviewed classification supplies* (KERNEL-CHECKED). For odd r, s with `BlankReturnDataEq`
(ReturnDataBridge.lean:57) r s, `blankReturnDataEq_iff` (ReturnDataBridge.lean:64) yields the three equalities
(visited sets, full rotor fields, complete records), and `blank_returns_classification`
(ReflectionReturns.lean:162) gives, for δ := `blankReturnChange` (CollisionRunConstraints.lean:50) r s,
exactly: δ ∈ A_r (`returns_delta_admissible` (ReflectionReturns.lean:69)); σ_s = `changedField`
(AdmissibleChange.lean:82) σ_r δ (`returns_field` (ReflectionReturns.lean:92)); δ∘ς = δ
(`returns_delta_reflect` (ReflectionReturns.lean:104)); δ = 0 on every component meeting the line, the origin
component included (`returns_delta_zero_of_meetsLine` (ReflectionReturns.lean:115)); λ_s = λ_r + δ. So δ ∈
C_r, and for r < s Z_r(δ) is `collision_column_run_constraint` (CollisionRunConstraints.lean:97) with
`collision_row_run_constraint` (CollisionRunConstraints.lean:108). Not supplied: δ ≠ 0
(`returns_label_separation` (ReturnSeparation.lean:66), for r < s), and N2–N4 (EARLIER PAPER CLAIMS,
docs/m6_planar_enclosure_report.md, lines 136–139).

*Free, upper and line components.* K is free if `StageAnchorFree` (ComponentToggle.lean:346) σ_r V_r p holds
for p ∈ K (a condition on the whole component). Free_r: the free components; Line_r: those meeting the line;
Up_r: those not meeting it whose half-edges satisfy `AboveLine` (AxisEdges.lean:219) (cells in rows ≥ 0).

**Lemma 1.1** (PAPER DEDUCTION; σ reflection-invariant). ς[p] = [p] ⟺ MeetsLine (tiling σ) p. ⇐: take q ~ p
with `OnMirrorLine` (AxisEdges.lean:56) q; `reflectEntry_fixed_iff` (AxisEdges.lean:103) gives `cross`
(Lattice.lean:22) (ς q) = q, so ς q = cross q (`cross_involutive` (Lattice.lean:23)) ~ q and ς p ~ ς q ~ q ~
p. ⇒: `not_connected_reflect_of_not_meetsLine` (SymmetricPair.lean:105), valid in any configuration. So Line_r
is the set of self-mirror free components.

**Proposition 1.2** (PAPER DEDUCTION). C_r ⊆ B_r ⊆ A_r; (i) B_r = C_r ⟺ Line_r = ∅; (ii) if Up_r ≠ ∅, line
vanishing does not imply reflection invariance in A_r. (i) ⇐: line components are then non-free and carry 0
(Proposition 2.1(b)). ⇒: for p in K ∈ Line_r, `memInd` (ComponentToggle.lean:132) σ_r p is admissible
(`memInd_admissible` (AdmissibleChange.lean:312)), reflection-invariant (`memInd_reflect`
(SymmetricPair.lean:142) with ς[p] = [p]) and 1 at p, which meets the line: it lies in B_r \ C_r. (ii) For p
in K ∈ Up_r, memInd σ_r p is admissible, 0 on every component meeting the line (`meetsLine_iff_of_connected`
(AxisIncidence.lean:52)), 1 at p and 0 at ς p. Whether Line_r = ∅ at actual odd returns is OPEN: `axis_zero`
(AxisZero.lean:37) makes the actual LABEL of a non-origin line component 0, which is not anchoring. The
strongest domain for actual collisions is C_r ∩ Z_r; results that also hold on A_r or B_r are marked.

## §2 The finite representation

**Proposition 2.1** (PAPER DEDUCTION; both directions proved in A.1). (a) Free_r is finite: each free
component contains the entry side of an arc of a visited cell, so |Free_r| ≤ 2|V_r| (`exists_visited_list`
(CriterionFinite.lean:60); no enumeration, presentation or budget). (b) Every δ ∈ A_r vanishes on every
non-free component (`AdmissibleChange.constant_on_connected` (AdmissibleChange.lean:146)): the field
`unvisited_zero` kills the components with a half-edge in an unvisited cell; `gamma_zero` the origin curve Γ_r
and every component through a cell of it; `next_gamma_zero` every component through a cell of `GammaCell`
(Companions.lean:38) (`lapSymbols` (Lap.lean:84) σ_r); `companion_zero` every component through a cell of
`CompanionCell` (Companions.lean:41) (lapSymbols σ_r). The line condition of C kills Line_r in addition. (c)
Rep_A: F₂^{Free_r} → A_r, Rep_A(z)(q) := z_{[q]} if [q] ∈ Free_r and 0 otherwise, is an additive bijection;
the inverse reads δ on one half-edge of each free component. (d) ς permutes Free_r (`StageAnchorFree.reflect`
(SymmetricPair.lean:125)); Free_r = Line_r ⊔ Up_r ⊔ ςUp_r; Rep_A(z) ∈ B_r ⟺ z_{ςK} = z_K for all K. Hence B_r
≅ F₂^{Up_r ⊔ Line_r}: one variable per mirror pair {K, ςK}, indexed by its upper member (a canonical choice),
and one per self-mirror component. (e) C_r ≅ F₂^{Up_r}, z ↦ Σ_{K∈Up_r} z_K · `pairChange`
(SymmetricPair.lean:138) σ_r p_K, p_K ∈ K. Self-mirror components are free variables in A and in B (where
reflection invariance does not constrain them) and zero in C. The three sets partition Free_r and every other
component carries 0: no component is omitted and no pair is counted twice. At a collision z_K = λ_r(K) +
λ_s(K).

## §3 The run equations

*Edge words.* For a maximal run H — a column, H(a) = (j, y₀ + a) with base side south, or a row, H(a) = (x₀ +
a, y) with base side west, a = 0, …, L, H(L) the far bounding cell — put δ_a := δ⟨H(a), base⟩ and π_a :=
`parity` (Symbols.lean:31) (σ_r (H a)). For δ ∈ A_r, δ_0 = δ_L = 0 (the bounding cells are unvisited), and at
H(a), a < L, the pair (d₁, d₂) is (δ_a, δ_{a+1}) up to order: the base side and its opposite lie on different
arcs (`Tile.noncrossing_partner` (TruchetTiles.lean:31)), so `arcEntry_pair` (Symbols.lean:119) and
`labels_arcEntry` (CertificateUniqueness.lean:63) apply, and the opposite side carries δ_{a+1} by
cross-consistency. From the count definitions (`positionCount` (ChangeParityCount.lean:46),
`columnChangeCount` (ChangeParityCount.lean:51), `rowChangeCount` (ChangeParityCount.lean:57), `natParity`
(Transport.lean:78)), A.2:

    Q_H(δ) = #{a < L : δ_a ≠ δ_{a+1}, π_a = 1} + #{a < L : δ_a = δ_{a+1} = 1}     (a natural number)
    q_H(δ) = Σ_{a<L} [π_a(δ_a + δ_{a+1}) + δ_a δ_{a+1}]
           = Σ_{a=1}^{L−1} (π_{a−1} + π_a) δ_a + Σ_{a=1}^{L−2} δ_a δ_{a+1}     (in F₂)     (★)

The middle line is the commission's Σ_{x∈H}[π(x)(d₁+d₂) + d₁d₂]: per cell, [M ∧ π = 1] + [B] is 0 or 1
(`not_changeMask_of_both` (AdmissibleChange.lean:107)) with parity π(d₁+d₂) + d₁d₂ (`changeMask_indicator`
(AdmissibleChange.lean:94), `bothArcs` (ChangeParityCount.lean:41)).

*Integer versus modulo-two counts.* Only the parity of the integer Q_H enters Z_r. The label balance
(`column_run_label_balance` (ChangeLabelBalance.lean:164), `row_run_label_balance`
(ChangeLabelBalance.lean:168)) is the integer identity Σ_{a<L}(−1)^a(δ̂_a + δ̂_{a+1}) = 0 (hats: natural
representatives); modulo 2 it says only that the number of mask cells, #{a : δ_a ≠ δ_{a+1}}, is even, which
the word itself shows. For the indicator of one free component K: H has an even number of cells with exactly
one arc on K; the number of cells with both arcs on K is unconstrained.

*In the variables* (δ_a = z_{K_a} if K_a := [⟨H(a), base⟩] is a variable of the class, δ_a = 0 otherwise):

    q_H(z) = Σ_K ℓ_K(H) z_K + Σ_{K≠K′} μ_{KK′}(H) z_K z_{K′},  with, modulo 2,
    ℓ_K(H) = Σ_{0<a<L, K_a = K} (π_{a−1} + π_a) + #{a : K_a = K_{a+1} = K},
    μ_{KK′}(H) = #{a : {K_a, K_{a+1}} = {K, K′}}.

A cell with both arcs on one component K gives δ_aδ_{a+1} = z_K² = z_K (Boolean reduction): two arcs of one
cell need not be two components. Two arcs of one cell never lie on the two members of a mirror pair (they lie
in opposite half-planes), so in B and C this is the only reduction. In cell terms ℓ_K(H) counts the cells of H
with exactly one arc on K and π = 1 plus those with both arcs on K; μ_{KK′}(H) counts the cells with one arc
on each.

*Mirrored equations* (PAPER DEDUCTION, A.2), δ ∈ B_r. (3.1) At ςx the pair (d₁, d₂) is a permutation of the
pair at x (`reflect_entrySides_different_arcs` (ReflectionLabels.lean:57)), and σ_r(ςx) = σ_r(x). (3.2) ς maps
the row run (x₀, y, L) onto (x₀, −1−y, L) position by position and the column run (j, y₀, L) onto (j, −y₀−L,
L) with the order reversed, a ↦ L−1−a. (3.3) Hence the mirrored run has the same natural count Q_H: a derived
duplicate.
(3.4) A column run containing a cell of row 0 also contains the cell of row −1 and is its own mirror; its
cells pair off as {x, ςx} with x ≠ ςx (`reflectCell_ne` (Reflection.lean:67)), so Q_H is even and q_H ≡ 0 on
B_r. Row runs are never self-mirror. So on B_r and C_r, Z_r is equivalent to the equations of the *upper runs*
— row runs in rows y ≥ 0 and column runs with y₀ ≥ 1 — whose cells carry only variables of Up_r ∪ Line_r (of
Up_r in C).

## §4 The quadratic structure

*Polarisation* (PAPER DEDUCTION, A.3). For arbitrary label functions δ, η (entry values d_i, e_i, edge words
δ_a, η_a): q_H(δ+η) + q_H(δ) + q_H(η) = Σ_{x∈H}[d₁e₂ + e₁d₂] = Σ_{a<L}(δ_aη_{a+1} + η_aδ_{a+1}) =: ⟨δ, η⟩_H,
an alternating bilinear form without π; in the variables ⟨z, z′⟩_H = Σ_{K≠K′} μ_{KK′}(H)(z_K z′_{K′} +
z_{K′}z′_K).

*Closure.* At the fixed (σ_r, V_r) each class is closed under addition with no further hypothesis: A by
`AdmissibleChange.add` (AdmissibleChange.lean:154), B by `reflection_compatible_add`
(ReflectionLabels.lean:162), C because line vanishing is additive. For δ, η in one class with Z_r(δ) and
Z_r(η): Z_r(δ+η) ⟺ ⟨δ, η⟩_H = 0 for every run. The solution set is a subspace exactly when the polar forms
vanish on it; this is not proved, and the set is not called a kernel. If every μ_{KK′}(H) vanishes, every q_H
is linear and the solution set is the kernel of z ↦ (Σ_K ℓ_K(H) z_K)_H. Otherwise full rank of the linear part
does not give uniqueness: z + zw = 0, w + zw = 0 has linear part the identity and the solution (1, 1) (pure
algebra, level (i)).

*Simplifications* (PAPER DEDUCTIONS, A.3). Let C be a `Certificate` (Certificate.lean:35) of (σ, V, o) and τ_a
its edge word at a maximal run H of V (τ_0 = τ_L = 0); `Certificate.cell_equation_arcs` (Certificate.lean:79)
gives π_a = τ_a + τ_{a+1}.
(4.1) ℓ_K(H) = Σ_{K_a=K}(τ_{a−1} + τ_{a+1}) + #{a : K_a = K_{a+1} = K}: the labels of the neighbouring edges;
the label of K itself occurs only in cancelling pairs (the planar report's A.6 remark, with the formula).
(4.2) Both-labels form: q_H(δ) = ψ_H(τ + δ) + ψ_H(τ), where ψ_H(v) := Σ_{a<L} v_a v_{a+1} is the parity of the
number of cells of H with label 1 on both arcs.
(4.3) Label form of the run law: with val σ(x) = 2·[`rotorOf` (Symbols.lean:34) σ x = right] + parity (σ x),
Σ_{a<L}(−1)^a val σ(H a) ≡ 2(rot_H(σ) + ψ_H(τ)) (mod 4), rot_H(σ) being the parity of the number of right
rotors on H. At an odd return, `column_run_symbol_balance` (VisitFluxRuns.lean:188), `row_run_symbol_balance`
(VisitFluxRuns.lean:193) and `oddCertificate_τ` (DecisionDomains.lean:273) give ψ_H(λ_r) = rot_H(σ_r) for
every maximal run of V_r.
(4.4) Hence Z_r(δ) ⟺ ψ_H(λ_r + δ) = rot_H(σ_r) for every H ⟺ changedField σ_r δ — same rotors, certificate
λ_r + δ (`changedCertificate` (AdmissibleChange.lean:239)) — is also run-balanced. This is the content of
`column_run_change_sum_zero_iff` (ChangeParityCount.lean:259), `row_run_change_sum_zero_iff`
(ChangeParityCount.lean:273), `column_run_change_balance_of_returns` (CollisionRunConstraints.lean:60) and
`row_run_change_balance_of_returns` (CollisionRunConstraints.lean:74): a REFORMULATION.
(4.5) The absolute system Λ_r: ψ_H(τ) = rot_H(σ_r) for every maximal run H, in unknowns τ(K), K ∈ Free_r, with
τ = λ_r elsewhere. For odd r and every C′ : Certificate σ′ V_r 1 with the rotor field and stored record of
σ_r, C′.τ = λ_r off Free_r (`delta_admissible` (ChangeClassification.lean:280), 2.1(b)): Λ_r has the same data
for all such alternatives, the solutions of Z_r in A_r are the translate of those of Λ_r by the actual free
labels, and a collision partner supplies a second actual solution — a statement about the mathematical object,
not a recovery procedure.
(4.6) Symmetry: q_H(changedField σ_r δ, δ) = q_H(σ_r, δ), since `parity_changedField`
(AdmissibleChange.lean:125) adds d₁ + d₂ to π and the mask count is even.
Beyond (★) and (4.5) no relation here is new: the even mask counts, (4.1)–(4.4) and the duplicates follow from
the cell equation and the label balance.

## §5 Conditions that force zero

Take a class with variable set I (Free_r; Up_r ⊔ Line_r; Up_r) and its effective runs (all; upper; upper).
(5.0) I = ∅ forces δ = 0: the no-free-variable case, not progress, and known at no odd return. An emitted
request at an odd return would give Up_r ≠ ∅: its paired change is admissible (`traceDX_input_pair_admissible`
(ReflectionReturns.lean:203)) and equals 1 on the request's component, which avoids the line
(`traceDX_input_not_meetsLine` (ReflectionReturns.lean:185)), so that component is free.
**Theorem 5.1** (successive elimination). If I = {K_1, …, K_n} and runs H_1, …, H_n are such that q_{H_k}
restricted to z_{K_1} = … = z_{K_{k−1}} = 0 is the function z_{K_k} — in coefficients: ℓ_{K_k}(H_k) = 1,
ℓ_{K_j}(H_k) = 0 for j > k, μ_{K_iK_j}(H_k) = 0 for k ≤ i < j — then every solution is 0 (induction on k).
Special case: each variable has a private run with odd coefficient.
**Theorem 5.2** (linear regime). If every μ_{KK′}(H) vanishes, every solution is 0 ⟺ the matrix (ℓ_K(H)) has
full column rank.
**Lemma 5.3** (extreme layers; A.4). For Ω ⊆ I nonempty and z = 0 off Ω, every run in the top row of the union
of the cells of Ω's components (in C: of their upper members) has a LINEAR equation: an interior edge of that
row on K ∈ Ω is the shared edge of a cap — two horizontally adjacent cells whose K-arcs are south–east and
west–south — its two neighbouring edges carry 0, and its coefficient is π_{a−1} + π_a = τ_{a−1} + τ_{a+1}, the
labels of the two outer edges. Likewise for the bottom row and the extreme columns.
**Theorem 5.4** (extreme-layer peeling). Start from Ω_0 := I and remove at each stage the variables that the
linear extreme-layer equations of Ω_k force to 0; if some Ω_k = ∅, every solution is 0. At the first stage in
C the outer edges lie on non-free or Line_r components, whose labels are the same for every C-alternative (as
in (4.5)).
**Proposition 5.5** (counting obstruction; A.5). If every δ ∈ C_r with Z_r(δ) is 0, then for every Ω ⊆ Up_r,
|Ω| ≤ Σ_{H upper} deg(q_H|_Ω) ≤ 2·#{upper runs with an interior edge on a component of Ω}, where q_H|_Ω sets
the other variables to 0.
What they use: ℓ needs the full parities π (equivalently the actual labels of the neighbouring components); μ
uses only the tiling and Free_r. Each hypothesis is a finite condition on (σ_r, V_r), not an established
property of actual returns; no existing theorem supplies any of them.

**Theorem 5.6** (conditional bridge; PAPER DEDUCTION from KERNEL-CHECKED steps). (ZF): for every odd r, every
δ ∈ C_r with Z_r(δ) is 0. Then OddBlankReturnDataInjective holds. For odd i ≠ j with BlankReturnDataEq i j
take r := min, s := max (`blankReturnDataEq_symm` (ReturnDataBridge.lean:76)); δ := blankReturnChange r s lies
in C_r (§1) and satisfies Z_r; (ZF) gives δ = 0; `collision_change_data` (CollisionRunConstraints.lean:88) and
`changedField_zero` (AdmissibleChange.lean:300) give σ_s = σ_r; `blank_stage_field_injective`
(ReturnSeparation.lean:61) gives r = s, a contradiction. With
`determinedByData_iff_oddBlankReturnDataInjective` (ReturnDataInjectivity.lean:110) this is determination.
What would have to hold: (ZF_r) at every odd r that is the smaller index of a pair with equal permitted data —
unknown in advance, hence at every odd r — including the sparseness of Proposition 5.5. (ZF) is established at
no odd r; it is sufficient, not shown necessary, and the weakest condition along this route (every actual
difference of such a pair is 0) restates the injectivity itself.

## §6 Surviving changes

**Proposition 6.1** (single pair; A.4). For K ∈ Up_r, pairChange σ_r p_K is nonzero (`pairChange_self`
(SymmetricPair.lean:188), distinctness by not_connected_reflect_of_not_meetsLine), admissible
(`pairChange_admissible` (SymmetricPair.lean:164)), reflection-invariant (`pairChange_reflect`
(SymmetricPair.lean:156)) and line-vanishing (`pairChange_zero_of_meetsLine` (SymmetricPair.lean:265)). It
satisfies Z_r ⟺ ℓ_K(H) = 0 for every upper run H. The responsible equation of a failure is an upper run with
ℓ_K(H) = 1 — for instance a run of an extreme layer of K with an odd number of caps whose two cells have
different symbol parities.
**Proposition 6.2** (uniform parity). If no cell has both arcs changed (no a with δ_a = δ_{a+1} = 1) and on
every maximal run all mask cells have one symbol parity, then Q_H is 0 or the mask count, both even: Z_r(δ).
For one pair: no cell with both arcs on K, and π constant on K's cells in each upper run (by the cell
equation: the other arcs at those cells carry one common label).
**Proposition 6.3** (interactions). For K ≠ K′ in Up_r the sum of the two pair changes survives ⟺ ℓ_K(H) +
ℓ_{K′}(H) + μ_{KK′}(H) = 0 on every upper run: two failing single pairs can survive together through the
both-arcs term.
**Theorem 6.4** (existence by counting; Chevalley–Warning over F₂, A.5). If |Up_r| > Σ_{H upper} deg q_H, then
C_r ∩ Z_r ≠ {0}; for Ω ⊆ Up_r with |Ω| > Σ_H deg(q_H|_Ω) a nonzero solution is supported on Ω. The survivor is
not identified; by `simultaneous_change` (AdmissibleChange.lean:282), `reflInvariant_changedField_iff`
(ReflectionLabels.lean:118) and `changedField_injective` (AdmissibleChange.lean:262) it defines a
reflection-invariant certified alternative with the rotor field, record and visited set of σ_r, different from
σ_r.
**6.5** (not survivors of the full problem). The indicator of K ∈ Line_r lies in B_r \ C_r and violates the
necessary line vanishing; the indicator of one member of a pair is not in B_r.
**6.6** (vacuity). Example E of the planar report has V ≡ true; maximal runs need an unvisited bounding cell,
so it has none and Z holds vacuously there (A.8).
*Levels.* 6.1–6.4 are statements about every configuration of the stated kind (level (ii)); their hypotheses —
an upper free component with ℓ_K ≡ 0, uniform parities, the counting inequality — are ASSUMED. Nonvacuity at
level (ii) (a certified configuration with a finite visited set satisfying them) is not established: no
concrete configuration may be constructed here. Level (iii) needs them at an actual odd return: OPEN. Level
(iv): OPEN, not claimed. At level (i) survivors and zero forcing both occur under the identities valid at
level (ii) (A.6). Even a level-(iii) survivor would show only that these constraints do not exclude that
alternative.

## §7 What the constraints add

*Direct assessment.* (1) Independent additional restrictions: established only at level (i) (A.6, System 1),
not at levels (ii)–(iv) — the planar witness lives on V ≡ true, where the Lean run system is vacuous. (2)
Partially redundant: yes — the mirror duplicates (with order reversal), the one linear relation Σ_rows q_H =
Σ_columns q_H on A_r (both are Σ_{x∈V_r}[π(d₁+d₂) + d₁d₂]), and (4.1)–(4.4). (3) Automatically satisfied on
identifiable classes: yes — every self-mirror column run on B_r, and the class of Proposition 6.2. (4)
Sufficient under new structural hypotheses: yes, Theorems 5.1, 5.2, 5.4. (5) Insufficiently understood to
decide at actual returns: yes — whether Up_r ≠ ∅, whether a peeling order or the counting inequality holds,
and whether the solution set is a subspace are OPEN.
*Proved, conjectured, unsuccessful.* Proved: §§1–6 as labelled (PAPER DEDUCTIONS). Conjectures: none is
advanced. UNSUCCESSFUL APPROACHES: an unconditional survivor family (complements; the all-ones change; two
components sharing all their cells, impossible for finite components since their cell set would be closed
under adjacency); an unconditional elimination from the extreme layers at actual returns (the cap coefficients
are labels of outer components, unavailable here); a relation among the upper equations beyond duplicates
(only: the sum of all upper equations is the sum over the upper halves of the self-mirror columns, which is
not a run equation).
*Beyond Z_r* (PAPER DEDUCTION, A.7). Z_r says nothing on self-mirror columns in B and C, but at a collision
`even_column_visit_flux_zero` (VisitFluxAxis.lean:65) gives q_{(j,0,L)}(δ) = 0 on the upper half-column for
every even j ≠ 0 with (j, L) ∉ V_r — the planar N4 in q-form: a further necessary condition, not part of Z_r
and not shown to follow from it.
*Access assumptions.* The variable sets and μ depend on σ_r only through its rotor field and stored record
(`tiling_eq_of_rotor` (ChangeClassification.lean:74), `gammaCell_eq_of_tiling` (ChangeClassification.lean:91),
`tiling_lap_eq_of` (ChangeClassification.lean:114), `companionCell_eq_of` (ChangeClassification.lean:108),
`exchanged_eq_of_record` (ChangeClassification.lean:120), `exchanged_lap_eq_of_record`
(ChangeClassification.lean:125)); ℓ needs π or λ_r, which are not permitted M6 data. A uniqueness argument
through ℓ would be mathematics, not a state-only recovery.
*Not claimed:* finite-observation recovery; a computable way to obtain the coefficients; reachability of a
surviving alternative; existence or nonexistence of a collision; determination on R from a class-level
example; that an abstract incidence example is a lattice example; that a certified alternative at an actual
return is another actual return. The withdrawn statement that a state invariant "cannot" exclude a collision
stays withdrawn; compatibility at class level does not show that stronger reasoning on actual returns is
impossible.
*Scope clarification.* "(i) every statement is about the blank start"
(docs/m6_collision_constraints_report.md, lines 116–117) applies to that milestone's actual-history
specialisations — the declarations of CollisionRunConstraints.lean, its [D10] and [S37]–[S48] (listed in A.8)
— and not to its general algebraic lemmas, the declarations of ChangeSymbols.lean, ChangeLabelBalance.lean and
ChangeParityCount.lean ([D1]–[D9], [S1]–[S36]), which hold for arbitrary σ, δ and V and, in [S6] and [S26],
for arbitrary cell sequences. That report is not edited.

## §8 Verdict

- **C**, an algebraic reduction: Z_r on A, B, C is exactly the finite quadratic system of Proposition 2.1 and
  (★), with the duplicate structure of §3 and the polar forms of §4. First unsupported implication: "δ ∈ C_r ∧
  Z_r(δ) ⟹ δ = 0" at the odd base return r of a pair with equal permitted data.
- **A**, conditional: Theorems 5.1, 5.2 and 5.4 force δ = 0 under explicit incidence hypotheses, all ASSUMED;
  the exact remaining bridge is (ZF) at every odd r, which gives OddBlankReturnDataInjective by Theorem 5.6;
  Proposition 5.5 shows that (ZF) requires sparseness of the upper free components relative to the upper runs.
- **B**, surviving changes: nonvacuous at level (i) (A.6); at level (ii) Proposition 6.1 (an exact single-pair
  criterion), Proposition 6.2 and Theorem 6.4 (existence under the counting inequality), with hypotheses
  assumed and nonvacuity at levels (ii)–(iii) open; level (iv) open.
- **D**, corrections: the planar report's A.6 uses an undefined T(K) (correct for the cells with exactly one
  arc on K), and its class-level witness is not an instance of the Lean run criterion (A.8); three claims of
  the sealed sketch are corrected (Provenance).

Open bridge: whether Z_r ∩ C_r = {0} at every odd r; whether Up_r ≠ ∅ at any odd r;
OddBlankReturnDataInjective is neither proved nor refuted. No next proof target is recommended: the decisive
question — how many upper free components an actual odd return has relative to its runs, and with which
parities (Proposition 5.5, Theorem 6.4) — concerns actual returns, and no formalisation of the algebra above
would settle it. The even half-column equations of §7 are recorded as the one further family of necessary
equations found, not as a target.

## Hypothesis table

K-C: kernel-checked inputs; PD: paper deduction; assumed: a hypothesis of the statement;
U: unproved at actual returns.

| Result | Hypotheses | Class | Level | Status |
|---|---|---|---|---|
| §1 supplied restrictions | odd r < s, BlankReturnDataEq r s | C, Z_r | (iv) nec. | K-C; pair assumed |
| Lemma 1.1, Prop. 1.2 | σ_r, V_r reflection-invariant | A, B, C | (ii), every r | PD on K-C |
| Prop. 2.1 | V_r finite; reflection invariance | A, B, C | (ii), every r | PD on K-C |
| (★), 3.1–3.4 | δ ∈ A_r; δ ∈ B_r for 3.1–3.4 | A, B | (ii), every r | PD |
| polarisation, closure | one (σ_r, V_r) | A, B, C | (i), (ii) | PD |
| (4.1)–(4.6) | a certificate; odd r in (4.3)–(4.5) | A | (ii), odd r | PD on K-C |
| Theorems 5.1, 5.2 | coefficient conditions | A, B, C | (ii) | assumed; U |
| Lemma 5.3 | Ω ≠ ∅, z = 0 off Ω | A, C | (ii), every r | PD |
| Theorem 5.4 | peeling reaches ∅ | A, C | (ii) | assumed; U |
| Prop. 5.5, Thm 6.4 | 6.4: counting inequality | C (A, B) | (ii) | assumed; U |
| Theorem 5.6 | (ZF) at every odd r | C | (iv) | assumed; U |
| Props 6.1–6.3 | K ∈ Up_r; ℓ or parity conditions | C | (ii) | assumed; U |
| Systems 1, 2 (A.6) | (Ax1)–(Ax3) | — | (i) | symbolic |
| half-columns (A.7) | a collision; j even, j ≠ 0 | C | (iv) nec. | pair assumed |

## Appendices

### A.1 The finite representation

(a) For a half-edge ⟨x, s⟩, `arcEntry_mem` (Symbols.lean:103) gives a side of its arc, s or its mate (one
tile-arc step away), that is an entry side (`arcEntry_entry` (Symbols.lean:100), `entry_iff_pair`
(Symbols.lean:96)). A free K contains a half-edge p of a visited cell (StageAnchorFree), so K = κ_i(p.cell)
for some i: Free_r ⊆ {κ_i(x) : V_r x = true, i = 1, 2}, the image of a finite set (a classical existence from
exists_visited_list). (b) If [p] is not free, some ⟨w, s⟩ ~ p lies in an unvisited cell or in a cell of
GammaCell σ_r, GammaCell (lapSymbols σ_r) or CompanionCell (lapSymbols σ_r); the matching zero field gives
δ⟨w, s⟩ = 0 and constancy gives δ = 0 on [p]. (c) [cross q] = [q] (`connected_cross_iff`
(ComponentToggle.lean:144)) and [internal q] = [q] give cross-consistency and arc constancy of Rep_A(z); a
half-edge of an unvisited or anchor cell has a non-free component, which gives the four zero fields.
Injective: evaluate at representatives. Onto: for δ ∈ A_r, z_K := δ p (p ∈ K) is well defined by constancy,
and Rep_A(z) = δ by (b). (d) StageAnchorFree.reflect (with the reflection invariance of σ_r and V_r) keeps
freeness; Rep_A(z)(ς q) = z_{ς[q]}, so Rep_A(z) ∈ B_r ⟺ z∘ς = z. The fixed points are Line_r (Lemma 1.1). For
K ∉ Line_r, `aboveLine_iff_of_connected_not_meetsLine` (SymmetricPair.lean:92) puts K on one side and
`aboveLine_reflect` (SymmetricPair.lean:65) puts ςK on the other: exactly one of them is in Up_r. (e) On B_r
the line condition sets the Line_r variables to 0 (non-free line components carry 0 already). Σ z_K pairChange
σ_r p_K is a finite sum of admissible changes (pairChange_admissible, AdmissibleChange.add, `admissible_zero`
(AdmissibleChange.lean:293)) and equals Rep_A of the ς-invariant extension of z by 0; conversely every δ ∈ C_r
is of this form.

### A.2 Edge words and reflection

For a column, cross ⟨H(a), north⟩ = ⟨H(a+1), south⟩ by the definition of cross; for a row, cross ⟨H(a),
east⟩ = ⟨H(a+1), west⟩. δ_0 is δ on the north side of (j, y₀ − 1) (on the east side of (x₀ − 1, y) for a row)
and δ_L is δ on the base side of H(L), both 0 by `unvisited_zero`. At a cell, d₁ = d₂ = 0 gives the count 0,
d₁ ≠ d₂ gives [π = 1], d₁ = d₂ = 1 gives 1 (the mask being excluded); in each case the parity is π(d₁ + d₂) +
d₁d₂. `positionCount_zero` (ChangeParityCount.lean:70) and `positionCount_succ` (ChangeParityCount.lean:74)
write each count as a sum over positions, natParity is additive, and the last line of (★) regroups by edges
using δ_0 = δ_L = 0. (3.1): the raw images of the two entry sides of x are sides of ςx on different arcs (exit
sides there, by isEntry_reflect), so by arcEntry_pair and labels_arcEntry their values are d₁(ςx), d₂(ςx) in
some order, and δ∘ς = δ makes them d₁(x), d₂(x). (3.2): ς(j, y₀ + a) =
(j, (−y₀ − L) + (L − 1 − a)); the bounding cells go to (j, −y₀) and (j, −y₀ − L − 1), unvisited by the
reflection invariance of V_r; rows keep the position. (3.3): a bijection of positions with equal cell values.
(3.4): if (j, 0) ∈ H, then (j, −1) = ς(j, 0) is visited and adjacent, hence in H; the mirror run shares a cell
with H and equals it; y₀ = −L/2, and the positions a ≠ L − 1 − a carry equal values. A nonempty column run
with all cells in rows ≥ 0 therefore has y₀ ≥ 1.

### A.3 Quadratic identities

Polarisation: (δ_a + η_a)(δ_{a+1} + η_{a+1}) = δ_aδ_{a+1} + η_aη_{a+1} + δ_aη_{a+1} + η_aδ_{a+1}, and the
π-terms are additive. (4.1): π_{a−1} + π_a = (τ_{a−1} + τ_a) + (τ_a + τ_{a+1}); a cell with both arcs on K
contributes the label of K once through each of its two edges. (4.2): π_a(δ_a + δ_{a+1}) + δ_aδ_{a+1} differs
from (τ_a + δ_a)(τ_{a+1} + δ_{a+1}) + τ_aτ_{a+1} by τ_aδ_a + τ_{a+1}δ_{a+1}, whose sum over a < L is τ_0δ_0 +
τ_Lδ_L + 2·Σ_{0<a<L} τ_aδ_a = 0. (4.3): val = 2[right] + parity (a closed table of `Symbol`
(Symbols.lean:24)), and for natural representatives π̂_a = τ̂_a + τ̂_{a+1} − 2τ̂_aτ̂_{a+1}; the middle sum
telescopes to τ̂_0 − (−1)^L τ̂_L = 0, and the rest is twice an alternating sum of indicators, whose residue
modulo 4 depends only on its parity, where the signs drop. (4.5): such a C′ belongs to changedField σ_r δ′ for
an admissible δ′ (`classification_iff` (ChangeClassification.lean:356)), C′.τ = λ_r + δ′, and δ′ vanishes off
Free_r. (4.6): π′(d₁ + d₂) + d₁d₂ = π(d₁ + d₂) + (d₁ + d₂) + d₁d₂ because (d₁ + d₂)² = d₁ + d₂.

### A.4 Extreme layers (Lemma 5.3, Theorem 5.4, Proposition 6.1)

Every arc joins one of north, south to one of east, west (`Tile.mate` (TruchetTiles.lean:15)). Let y* be the
top row of the cells of Ω's components (a finite set: they are visited) and x a cell of row y* with an arc α
on K ∈ Ω. If α contained north, its cross would put K in row y* + 1; so α is south–east or south–west, and the
other arc of x contains north, its component reaches row y* + 1 and is not a component of Ω. If α is
south–east, the cross of its east side is the west side of x + (1, 0), whose arc on K avoids north and is
therefore west–south; symmetrically for south–west. So the cells of row y* meeting K pair into caps, both
cells visited, hence in one maximal row run. In that run's edge word an interior edge on K is the shared edge
of a cap; its neighbours lie on the other arcs of the cap cells (the west side of the left cell, the east side
of the right cell) and carry 0 when z vanishes off Ω, so (★) is Σ_caps (π_{a−1} + π_a) z_K, and the cell
equation turns the coefficient into τ_{a−1} + τ_{a+1}. Bottom row: caps north–east/west–north, outer arcs
through south; extreme columns: vertical caps, outer arcs through west, respectively east. In C, for the upper
members, the outer arcs of the bottom row y_* cross into row y_* − 1, which for y_* = 0 means the line (value
0 in C); outer components contain an upper cell, so they are not lower members; an extreme column run may be
self-mirror, its equation then identically 0 on C (3.4). Peeling: by induction every solution vanishes off
Ω_k; the extreme-layer equations are equations of Z_r and, with z = 0 off Ω_k, linear. Proposition 6.1 is (★)
at z = e_K on the upper runs, the lower runs being duplicates and the self-mirror columns void.

### A.5 Counting

Chevalley–Warning over F₂: let f_1, …, f_m : F₂^n → F₂ be polynomial functions with Σ deg f_i < n. The
indicator of the common zero set is Π_i (1 + f_i), of degree < n; the reduction z_k² = z_k does not raise
degrees, so every monomial omits a variable and sums to 2^{n−|S|} ≡ 0 over F₂^n: the number of common zeros is
even. Apply it on F₂^{Up_r} to the finitely many nonzero upper-run polynomials (V_r is finite), deg q_H ≤ 2
being the degree of the reduced polynomial of §3, which represents q_H uniquely: z = 0 is a common zero, so Σ
deg q_H < |Up_r| gives a second one. For Ω restrict to z vanishing off Ω; q_H|_Ω ≢ 0 only if an interior edge
of H lies on a component of Ω. Proposition 5.5 is the contrapositive.

### A.6 Level (i): abstract incidence systems

Axioms, each true at level (ii) by §3: (Ax1) each cell lies in one row-run and one column-run, and two cells
never share both; (Ax2) each variable has an even number of slots in each run, with zero signed sum over the
positions; (Ax3) π(x) = ζ(slot 1) + ζ(slot 2) for symbolic labels ζ of the slot classes (variables or fixed
classes; fixed classes carry the value 0). The run polynomial is Σ_{x∈H}[π(x)(y₁ + y₂) + y₁y₂].
System 1: cells ξ₁, ξ₂ (row 1) and ξ₃, ξ₄ (row 2); columns {ξ₁, ξ₃}, {ξ₂, ξ₄}; one variable z with one slot in
each cell, the other slots fixed with labels ζ₁, …, ζ₄. The polynomials are (ζ₁ + ζ₂)z, (ζ₃ + ζ₄)z, (ζ₁ +
ζ₃)z, (ζ₂ + ζ₄)z: z = 1 survives exactly when ζ₁ = ζ₂ = ζ₃ = ζ₄ and is excluded otherwise.
System 2: rows (ξ₂, ξ₁, ξ₃) and (ξ₅, ξ₄, ξ₆) in this order; columns {ξ₁, ξ₄}, {ξ₂, ξ₅}, {ξ₃, ξ₆}; slots ξ₁ =
ξ₄ = (z, w), ξ₂ = (z, ·), ξ₃ = (w, ·), ξ₅ = (z, ·), ξ₆ = (w, ·), the fixed classes labelled ζ₂, ζ₃, ζ₅, ζ₆ and
the variables ζ_z, ζ_w. Row 1 gives (ζ_w + ζ₂)z + (ζ_z + ζ₃)w + zw, row 2 the same with ζ₅, ζ₆; the columns
give 0, (ζ₂ + ζ₅)z and (ζ₃ + ζ₆)w. Under ζ₂ = ζ₅ = ζ_w and ζ₃ = ζ₆ = ζ_z every equation is zw = 0, whose
solution set (z = 0 or w = 0) is not closed under addition. These are level-(i) objects; no lattice
realisation is claimed.

### A.7 The even half-columns

Let r < s be odd with BlankReturnDataEq r s, δ := blankReturnChange r s ∈ C_r, j even, j ≠ 0, (j, L) ∉ V_r.
The edge ⟨(j, 0), south⟩ = `axisHalfEdge` (AxisEdges.lean:40) j is on the line (`onMirrorLine_axisHalfEdge`
(AxisEdges.lean:65)), its component meets the line (`meetsLine_of_onLine` (AxisIncidence.lean:60)), so δ = 0
there; δ⟨(j, L), south⟩ = 0 by unvisited_zero. `column_change_sum_emod_four` (ChangeParityCount.lean:215) at
y₀ = 0 makes the signed change sum Σ_{a<L}(−1)^a `changeContribution` (ChangeSymbols.lean:35) σ_r δ (j, a)
congruent to 2·q_{(j,0,L)}(δ) modulo 4. At k = r and k = s, even_column_visit_flux_zero with
`blank_symbol_val_eq_visitTotal_mod_four` (VisitFluxSymbols.lean:41) and `alternatingSum_emod_four_congr`
(VisitFluxSymbols.lean:46) gives Σ_{a<L}(−1)^a val σ_k(j, a) ≡ 0 (mod 4) (V_s = V_r), and
`column_changedField_sum_sub` (ChangeSymbols.lean:85) with σ_s = changedField σ_r δ makes the signed change
sum ≡ 0. So q_{(j,0,L)}(δ) = 0. Summed over all self-mirror columns (j even or odd) these polynomials equal
Σ_{upper rows} q_H + Σ_{upper columns} q_H, so their total follows from Z_r; the individual equations are not
shown to. At j = 0, `axis_column_symbol_flux_emod_four` (VisitFluxAxis.lean:52) gives instead
s − r ≡ 2·q_{(0,0,L)}(δ) (mod 4), the planar N3 in q-form; odd columns give no such equation here.

### A.8 Citations and discrepancies

Every declaration is cited where it is used: §1 the definitions and the classification (ReflectionReturns,
ReturnDataBridge, ReturnSeparation, SymmetricPair, AxisEdges, AxisIncidence, AxisZero); §2 and A.1 the
components and anchors (ComponentToggle, Companions, Lap, Symbols, CriterionFinite, AdmissibleChange); §3 and
A.2 the run algebra (Symbols, TruchetTiles, CertificateUniqueness, ChangeParityCount, ChangeLabelBalance,
Reflection, ReflectionLabels); §4 and A.3 the certificate identities (Certificate, VisitFluxRuns,
DecisionDomains, AdmissibleChange, ChangeClassification, CollisionRunConstraints); §5 the bridge
(ReflectionReturns, ReturnDataBridge, CollisionRunConstraints, ReturnSeparation, ReturnDataInjectivity); §6
the survivors (SymmetricPair, AdmissibleChange, ReflectionLabels); §7 and A.7 the access lemmas and the
half-columns (ChangeClassification, VisitFluxAxis, VisitFluxSymbols, ChangeSymbols). The
CollisionRunConstraints.lean declarations of the scope clarification are blankReturnChange (§1),
`blankReturnChange_apply` (CollisionRunConstraints.lean:54), the two run-change balances of returns (§4),
collision_change_data (§5), the two collision run constraints (§1),
`collision_column_run_constraint_at_returns` (CollisionRunConstraints.lean:118),
`collision_row_run_constraint_at_returns` (CollisionRunConstraints.lean:125),
`column_run_excludes_changed_return_of_sum` (CollisionRunConstraints.lean:133),
`row_run_excludes_changed_return_of_sum` (CollisionRunConstraints.lean:140),
`column_run_excludes_changed_return` (CollisionRunConstraints.lean:148) and `row_run_excludes_changed_return`
(CollisionRunConstraints.lean:157). Discrepancies (the earlier reports are not edited). (1)
docs/m6_planar_enclosure_report.md, line 254: "For a single curve K, #(H ∩ T(K)) is even" — T(K) is defined
nowhere in that report. Read as the cells of H with exactly one arc on K, the evenness is the mod-2 label
balance and the conclusion holds, as in (4.1); read as all cells meeting K it would need the number of cells
with both arcs on K to be even, which the balance does not supply. (2) The same report, lines 143–149 and
245–247: "q_H = 1 on row 20" for the class-level twins is a sum over the whole row 20 of V ≡ true. A
`MaximalRowRun` needs an unvisited bounding cell, so V ≡ true has no maximal run and the Lean criterion has no
instance there; the passage uses the whole-row reading of (R⁺) (line 114). This is a scope point relative to
the later Lean definitions, compatible with correction (c) (lines 307–319), not an internal error. No further
discrepancy was found in the three reports beyond the scope clarification of §7.

## Provenance

- Baseline 89e3e8880bf5a2347c9b730940c2cb581835897b. The branch
  lean/m6-simultaneous-run-constraints-2026-11-14 and the record
  docs/m6_simultaneous_run_constraints_instruction_verbatim.md (243 lines, 14,592 bytes, sha256 a9992645…2482;
  its last 237 lines are the commission) are the orchestrating session's (GMT, 2026-11-14): paste
  16:33:37.652Z; first clock reading 16:34:02, in its preflight (HEAD = baseline on
  lean/m6-collision-constraints-2026-11-14, 17 untracked entries, no tracked change); commission saved
  16:35:37 and compared by script with the transcript (equal up to the final newline; the paste's code fence
  is not part of it); baseline hashed 16:36:38–16:36:45 (4,907 tracked files; 87 archive directories, 4,339
  files; 1,514 untracked; 72 branches, 4 tags, no upstream); branch 16:36:50 (reflog); record composed
  16:37:22 and placed by one cp (file time 16:37:29) before any Lean source, report or evidence was read. It
  then read the sources (eight of the twelve modules in full, ChangeParityCount in part, VisitFluxRuns, parts
  of two reports) and wrote a sealed sketch and the brief, paper only. Its disclosure: while preparing the
  sketch it mentally checked one algebraic identity on three small abstract counter patterns (not states of
  the blank history, not candidates, no walk stepped); no claim of the sketch rests on those checks.
- This agent (UTC, date -u): brief and commission confirmed by sha256 and read; clock from 17:04:17; preflight
  to 17:06:47 (HEAD, branch, 18 porcelain lines, 4,907 tracked, 4 tags, 73 branches, no upstream, report
  absent, record verified; preservation 4,907 / 4,339 / 1,514 OK). Read in full: the twelve modules, the three
  reports, AGENTS.md (its pointers into the reference trees not followed), Symbols, Lattice, TruchetTiles,
  TilingConnectivity, Certificate, VisitFluxAxis; in part: Reflection, ReflectionLap, ComponentToggle,
  CertificateUniqueness, AlternatingGraph, AxisEdges, AxisIncidence, AxisZero, CriterionFinite,
  DecisionDomains; declaration lines of VisitFlux, VisitFluxRuns, VisitFluxSymbols, Transport, Companions,
  Anchors.
- First pass hashed and made read-only 17:34:09 (sha256 9d3571ea…1251); the sealed directory first listed
  17:34:28. Adopted after re-derivation: the edge words, (4.2) with (4.6), (4.5), Proposition 5.5 and Theorem
  6.4. Corrected: the sketch's "two sides lie on different arcs iff opposite" (only ⟹ holds: the tile neSw
  pairs north with east, so north and west lie on different arcs); its wording that (ZF_r) holds through
  vacuity (no source gives Up_r = ∅ at any odd r); its class-level independence (the V ≡ true witness has no
  Lean maximal run). Not checked, not adopted: its scenario for detached loops (lap dynamics).
- cite_check.py on the citation list: 17:43:32, exit 0. Final state check 17:47:56–17:48:42 (preservation as
  before, porcelain unchanged, report absent, nothing staged).
- Nothing was compiled; no verifier, solver or enumeration was run; no concrete field, lap, trajectory,
  configuration or assignment was evaluated by hand, by machine or mentally; Systems 1 and 2 are symbolic.
- Mathematical failures: §7 (unsuccessful approaches) and the corrected sketch claims above. Tooling failures
  and refusals of Phase A: none recorded in this agent's clock.
- Conduct (one Bash call per message, the leading `cd`, `git -C`, `python3 -I`, the reading rules) is audited
  by the orchestrating session from the transcript; this report makes no self-assessment of it.
- Placement (the orchestrating session; GMT). By the brief's rule the subagent wrote no report file: it
  returned this text in its pre-commit hand-back (18:01:21), and the orchestrating session placed the file
  after the review described in the next item. Its changes, all of them: the title set as a two-line setext
  heading and paragraphs with a line of more than 110 characters re-wrapped (wording unchanged, checked token
  by token); the bijection of Proposition 2.1 renamed from Φ_A to Rep_A, because Φ_r has a meaning in the
  planar-enclosure report (its line 74 and correction (h)); the notation sentence of the Status paragraph
  amended (Rep_A listed; "fixed in §§1–4" replaced by "fixed where they first occur"; the two cautions on A_r,
  B_r, C_r and on δ_a added); a blank line inserted before "Open bridge" in §8, so that the paragraph is not
  absorbed into the list above it; this item and the next.
- Review before placement (the orchestrating session). The repository state: HEAD the baseline, nothing
  staged, the three preservation lists 4,907 / 4,339 / 1,514 OK, the record unchanged, and no entry of either
  reference tree newer than a marker set before the subagent started (a metadata check). The subagent's
  transcript, by script, on the submitted commands: 82 tool calls (39 Read, 38 Bash, 4 Write, the hand-back),
  no result flagged as an error or a refusal; one Bash call per message, each led by the `cd` into the
  repository; git read-only; `python3 -I` once, for the citation checker; no compiler, prover, verifier or
  solver; the four Write calls are its notes; the command hashing the first pass was submitted at 17:34:08 and
  the first call naming the sealed directory at 17:34:26. The citation checker on the returned text (140
  citations, all exact) and on the placed file; the line references to the earlier reports. A line-by-line
  reading against the sources, re-deriving on paper (★), 3.1–3.4, the polarisation, (4.1)–(4.6), Lemma 5.3,
  Theorems 5.1, 5.2, 5.4 and 5.6, Propositions 5.5 and 6.1–6.3, Theorem 6.4, Systems 1 and 2 and A.7: no
  mathematical error was found. The sealed sketch's scenario for detached loops stays unverified and is not
  part of this report. §§1–8 have 3,855 words; the range 2,500–3,500 was the brief's figure, not the
  commission's.

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating
Claude Fable 5.2 session.

## Corrections and clarifications (appended 2026-11-15; m6-simultaneous-run-constraints-corrections)

This section records four clarifications of the report above, reviewed and commissioned by the
author; it adds no new result. Everything above its heading is the report as committed at
1ae5c68d82cf4910cd03263e441067892c6d1b96 (557 lines, 48,595 bytes, sha256
fc5204d19687f045ec14147ad12e929030ca32904e0d02f5e01bd60e8901cb5c), unchanged byte for byte; line
numbers in this section are lines of that file. Where this section and a passage above differ, this
section is the corrected reading.

**(a) Mixed quadratic terms: unordered pairs.** §3, line 126, writes "q_H(z) = Σ_K ℓ_K(H) z_K +
Σ_{K≠K′} μ_{KK′}(H) z_K z_{K′}" and §4, lines 151–152, "⟨z, z′⟩_H = Σ_{K≠K′} μ_{KK′}(H)(z_K z′_{K′} +
z_{K′}z′_K)"; the index K ≠ K′ leaves open whether the pairs are ordered. By its incidence definition,
line 128, "μ_{KK′}(H) = #{a : {K_a, K_{a+1}} = {K, K′}}", μ depends only on the set {K, K′}
and is symmetric; over ordered pairs each mixed term would be counted twice and cancel over F₂, so
that reading is not the intended formula. With an arbitrary total order < on the finite variable set
of the class (equivalently, a sum over its two-element subsets, each once):

    q_H(z) = Σ_K ℓ_K(H) z_K + Σ_{K<K′} μ_{KK′}(H) z_K z_{K′},
    B_H(z, z′) := ⟨z, z′⟩_H = Σ_{K<K′} μ_{KK′}(H)(z_K z′_{K′} + z′_K z_{K′}).

PAPER DEDUCTION: under the substitution of line 124, the last line of (★) gives, for an edge pair a,
a + 1 on two different variables, the one monomial of that unordered pair, which μ counts, and for a
pair on one variable K the square z_K² = z_K, which the linear coefficient keeps through its term at
line 127, "#{a : K_a = K_{a+1} = K}" (the reviewed Boolean reduction, unchanged); the linear part is
additive, so q_H(z + z′) + q_H(z) + q_H(z′) leaves z_K z′_{K′} + z′_K z_{K′} for each monomial. Neither
formula depends on the order chosen. The elimination conditions and the pair arguments use this
convention: Theorem 5.1, line 200, "μ_{K_iK_j}(H_k) = 0 for k ≤ i < j", one condition per unordered
pair; the linear regime (lines 158 and 202); Proposition 6.3, lines 245–246, "ℓ_K(H) + ℓ_{K′}(H) +
μ_{KK′}(H) = 0", with the one mixed coefficient of {K, K′}; Proposition 6.1 uses q_H(e_K) = ℓ_K(H)
(A.4), with no mixed term and the Boolean term inside ℓ_K(H). The degrees of Proposition 5.5, Theorem
6.4 and A.5 are those of this reduced polynomial. All stand as stated; ℓ and μ are unchanged.

**(b) Polarisation: separate the two hypothesis levels.** §4, lines 149–150, states "For arbitrary
label functions δ, η […] = Σ_{x∈H}[d₁e₂ + e₁d₂] = Σ_{a<L}(δ_aη_{a+1} + η_aδ_{a+1})"; that generality
is right for the first equality only. For arbitrary label functions δ and η, at a fixed σ and finite
interval H, the cellwise identity is

    q_H(δ+η) + q_H(δ) + q_H(η) = Σ_{x∈H}(d₁e₂ + e₁d₂)

(PAPER DEDUCTION): `columnChangeParity` (ChangeParityCount.lean:62) and `rowChangeParity`
(ChangeParityCount.lean:66) take any label function and interval, with cell parity π(d₁ + d₂) + d₁d₂
(lines 113–115); for δ + η the π-terms cancel and (d₁ + e₁)(d₂ + e₂) + d₁d₂ + e₁e₂ = d₁e₂ + e₁d₂.
The edge-word expression Σ_{a<L}(δ_aη_{a+1} + η_aδ_{a+1}) requires arc constancy and
cross-consistency for BOTH δ and η on the same tiling, that of σ: δ((tiling σ).internal p) = δ p and
δ(cross p) = δ p for all p, and the same for η. Then at H(a), a < L, the base side and its opposite
lie on different arcs (`Tile.noncrossing_partner` (TruchetTiles.lean:31)), so `arcEntry_pair`
(Symbols.lean:119) and `labels_arcEntry` (CertificateUniqueness.lean:63) give (d₁, d₂) =
(δ_a, δ_{a+1}) and (e₁, e₂) = (η_a, η_{a+1}), or both pairs reversed — one common order, fixed by the
colour, the tile and the base side — once cross-consistency moves the opposite side's values to
δ_{a+1} and η_{a+1}; d₁e₂ + e₁d₂ is the same in either order. The two properties are the fields
cross_consistent and arc_constant of `AdmissibleChange` (AdmissibleChange.lean:63), so they hold for
changes in A_r, hence also B_r and C_r. The unrestricted wording of the edge-word equality is withdrawn.
Neither identity uses the zero boundary conditions δ_0 = δ_L = 0. They enter where an edge word is
regrouped or its end edges are dropped — lines 380–381, "the last line of (★) regroups by edges using
δ_0 = δ_L = 0", hence the variable forms of (a); the even mask count (lines 120–121) in (4.6) and
Proposition 6.2; (4.2) (lines 395–396) — and follow there from admissibility and the unvisited
bounding cells of a `MaximalColumnRun` (VisitFluxRuns.lean:178) or `MaximalRowRun`
(VisitFluxRuns.lean:183): unvisited_zero at the far bounding cell gives δ_L = 0, and cross_consistent,
followed by unvisited_zero at the near one, gives δ_0 = 0 (A.2, lines 376–377). The intended
applications — closure (lines 154–157), B_H in the variables, Proposition 6.3 — take δ, η in one class
on maximal runs of V_r, where all of this holds: they remain valid.

**(c) Abstract systems: fixed changes versus fixed base labels.** A.6, lines 436–437, has "(Ax3)
π(x) = ζ(slot 1) + ζ(slot 2) for symbolic labels ζ of the slot classes (variables or fixed classes;
fixed classes carry the value 0)", and line 437 "The run polynomial is Σ_{x∈H}[π(x)(y₁ + y₂) + y₁y₂]";
the clause does not say which value is 0. A fixed class has change value y = 0; its base certificate
label ζ is a fixed symbolic parameter and is not thereby zero. Thus ζ supplies the base labels in
π(x) = ζ(slot 1) + ζ(slot 2); y supplies the change values in the run polynomial; variable classes may
change; fixed classes have y = 0 while retaining their base ζ. This reading gives the printed
polynomials (PAPER DEDUCTION, every label symbolic): in System 1 the base label of z enters each cell's
π and cancels in each run, which holds two slots of z; in System 2 the first row is (ζ_z + ζ₂)z +
[(ζ_z + ζ_w)(z + w) + zw] + (ζ_w + ζ₃)w = (ζ_w + ζ₂)z + (ζ_z + ζ₃)w + zw, as printed at line 443, and
the second row and the columns follow alike. Reading the clause as ζ = 0 on fixed classes would not
describe the intended examples: they keep the fixed labels as symbols — line 439, "the other slots
fixed with labels ζ₁, …, ζ₄"; lines 442–443, "the fixed classes labelled ζ₂, ζ₃, ζ₅, ζ₆ and the
variables ζ_z, ζ_w" — and state their outcomes as conditions on them: line 440, "z = 1 survives exactly
when ζ₁ = ζ₂ = ζ₃ = ζ₄ and is excluded otherwise"; line 444, "Under ζ₂ = ζ₅ = ζ_w and ζ₃ = ζ₆ = ζ_z".
Read as ζ = 0, these fixed labels would not be parameters at all. The systems keep their level-(i)
status (lines 445–446, "These are level-(i) objects; no lattice realisation is claimed."): no lattice
realisation, actual-return instance or collision is inferred, and no new assignment is used to
illustrate the correction; their uses at lines 262–263, 268, 314 and 347 stand.

**(d) Provenance: qualify the blanket no-evaluation statement.** The Status paragraph, line 5, opens
"PAPER-ONLY: nothing was compiled, run or evaluated." The Provenance holds the accounts of two parties:
the orchestrating session's items (lines 496–509 and 532–554; line 499: "are the orchestrating
session's"), whose disclosure opens at lines 507–508 with "Its disclosure: while preparing the
sketch it mentally checked one algebraic identity on three small abstract counter patterns", and the
subagent's items (lines 510–531, opened at line 510 by "This agent"), among them line 526, "Nothing
was compiled; no verifier, solver or enumeration was run". Line 5 is qualified as follows. No compiler,
verifier, solver, enumeration or tool-executed empirical evaluation occurred, as recorded (lines
505–507, 526–527 and 546–547). The orchestrating session disclosed mentally checking one identity on
three small abstract counter patterns. Those checks were outside the commission's prohibition on
concrete assignment evaluation. The subagent's account and the orchestrating session's disclosure
remain separately attributed: lines 526–527 are the subagent's account of its own work, lines
507–509 the orchestrating session's of its own. No mathematical conclusion is justified by those
checks; the report relies on its symbolic derivations. The disclosure stands as written, the checks
are not repeated, and commit 1ae5c68d is not amended.

**Scope.** These clarifications preserve the intended mixed, conditional verdict. The finite algebra,
conditional zero-forcing arguments and counting argument remain paper deductions, not new Lean results.

Neither zero forcing nor a surviving nonzero class-C change has been established at an actual
odd return by this milestone. OddBlankReturnDataInjective remains neither proved nor refuted.

No further formalisation or investigation is started.

**Provenance of this section.** GMT, 2026-11-15; three items, separately attributed.
(1) The orchestrating session's: the commission (pasted 11:25:54) is recorded verbatim, with the
session's clock readings, in docs/m6_simultaneous_run_constraints_corrections_instruction_verbatim.md
(150 lines, the last 144 the commission; sha256
b3923833dfafb8429ada1aae326ed4d89e3b09d27fbe564e5e6441c849e7e5c0), placed 11:30:09, before the report or
any Lean source was read. Its own check of (c): it re-derived the printed polynomials of Systems 1 and 2
with every label symbolic and, to see what the reading ζ = 0 on fixed classes does, set the fixed labels
of both systems to 0 in those polynomials and in the stated conditions, in its reasoning only; it did
not repeat the checks disclosed at lines 507–509. Nothing in this section rests on that step.
(2) The subagent's: read the baseline and earlier record in full and cited sources; first pass 12:08:29
(sha256 6510801d…1d204d); sealed note first listed 12:08:35; reconciliation added Proposition 6.2 to
(b); quote_check.py and cite_check.py exit 0 (12:17:24, 12:32:44). Derivations symbolic but one step
(logged 12:01:39): it set System 1's fixed labels to 0, against its brief; nothing rests on it. Phase A
tooling failures and refusals: none recorded. Conduct is audited by the orchestrating session from the
transcript; this section makes no self-assessment of it.
(3) The orchestrating session's: the subagent returned this text (12:39:32) and wrote nothing in the
repository. Checked before the append: the repository and its hash lists; the subagent's submitted
commands, by script (no compiler, verifier or solver; no refused or failed call); the 20 quotations and
8 citations, with the two checkers; (a)–(d) read against the baseline, (a)–(c) re-derived on paper.
Changed in the returned text: in (b) one clause reworded, the reversed order of the pairs spelled out,
the word 'only' dropped before the list of uses; in (c) the last sentence made a statement about this
text; here item (1) rewritten (its times left to the record, its own step stated plainly), item (2)
re-wrapped only, item (3) added — composed 12:48:40, the append being its next command.

This section was written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by,
the orchestrating Claude Fable 5.2 session.
