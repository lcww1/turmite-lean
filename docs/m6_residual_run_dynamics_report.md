Residual components and their run constraints along the blank history (m6-residual-run-dynamics)
================================================================================================

**Status.** Mixed outcome (§6). On two classes of components of the blank history, each quantified
over every return and neither shown to occur at one, the lap dynamics decide the run constraints of
the paired change. For the primordial (never re-formed) free upper components, every combination of
their paired changes is a class-C change, nonzero unless every coefficient vanishes, that satisfies
every run equation, every even half-column equation and the corner condition (Cor) of §4 (outcome B;
occurrence: EXISTENCE NOT PROVED). For a component re-formed at its last contact from cells of that
lap's origin curve alone, an odd number of them exchanged, the paired change violates an upper row
equation at every stage of its persistence (outcome A, for single pairs only; occurrence: EXISTENCE
NOT PROVED). In general the lap dynamics fix, cell by cell, whether the last visit exchanged the cell,
but no law found controls how such cells fall into runs (outcomes C, D); the first unsupported
implication is still zero forcing at odd returns, which is not weaker than the determination problem.
PAPER-ONLY: nothing was compiled and no verifier, solver or enumeration was run; conduct disclosures
are in the Provenance.

Labels: KERNEL-CHECKED (a declaration at the baseline 53976bd9, cited `name` (File.lean:N)); EARLIER
PAPER CLAIM (a passage of an earlier report, cited by line); PAPER DEDUCTION (new, complete,
uncompiled; proofs in the appendices); CONDITIONAL (with EXISTENCE NOT PROVED when the hypothesis is
an occurrence); CONJECTURE (none is advanced); UNSUCCESSFUL APPROACH; OPEN; REFORMULATION. Scope
tags: (α) what is quantified over; (β) whether odd r is needed; (γ) the single actual history, a
certified alternative at an actual return, or two actual returns. Every index is one of the original
blank start. Notation: σ_k, V_k, λ_k, K, δ_K, r, A, B, C, Z_r and q as in the commission; ς, Free_r,
Up_r, Line_r, ℓ_K(H), Q_H, q_H and (ZF) as in the corrected simultaneous-run-constraints report; Γ_k
is the origin component of the tiling of σ_k; π_k(x) is the parity of σ_k(x); M(x) and B(x) are the
mask and both-arcs predicates, as at line 165 of the collision-constraints report. New symbols, not
used with another meaning in the reports quoted: Y, any non-origin component, its formation stage
θ(Y) and a graze (§1); χ_{σ,δ}(x), the count weight (§2); Def_m(K), the even cells of K, and Prim_r,
the primordial members of Up_r (§3); the corner condition (Cor) (§4). Results are numbered Facts 1–4,
Lemmas 1–3 and Theorems or Propositions I–VII.

## §1 Objects, conventions and the three events

At a return r of the blank start (`blank` (Returns.lean:44), `blank_blockAligned` (Returns.lean:46)),
σ_r = `lapIter` (Transport.lean:57) r blank, V_r = `visitedIter` (Transport.lean:61) r blank
`emptyVisited` (Returns.lean:51), and λ_r = `historyParity` (DecisionDomains.lean:269) blank
blank_blockAligned r. K is the component of a half-edge p in `tiling` (Symbols.lean:37) σ_r, with
`StageAnchorFree` (ComponentToggle.lean:346) σ_r V_r p and not meeting the line in the sense of
`MeetsLine` (AxisIncidence.lean:48). Its mirror partner ςK is distinct from K, by
`not_connected_reflect_of_not_meetsLine` (SymmetricPair.lean:105), and δ_K is
`pairChange` (SymmetricPair.lean:138) σ_r p, the sum of the two indicators
`memInd` (ComponentToggle.lean:132) of K and ςK. Conventions carried forward from the corrected
report: mixed terms are summed over unordered pairs, Σ_{K<K′}; edge-word and balance identities are
used only for label functions that are arc-constant and cross-consistent for the tiling at hand (each
label function to which one is applied below is shown or assumed to have both properties), with the
two boundary zeros derived, where used, from unvisited bounding cells or, at the lower end of a
half-column, from line avoidance; a fixed component has change value 0 and keeps its base label; both
members of a mirror pair carry one variable z_K.

Standing facts (KERNEL-CHECKED). Fact 1: λ_{k+1}(q) = λ_k(q) + [q ∈ Γ_k] for every half-edge q, by
`stageCertificate_succ_τ` (ContactParity.lean:126), `stageCertificate_eq_history` (History.lean:109),
`lapLabels` (Lap.lean:102). Fact 2: λ_k is the label function of `stageCertificate` (Returns.lean:174),
a `Certificate` (Certificate.lean:35) of (σ_k, V_k) whose origin label is natParity k, by
`originIter_eq` (Transport.lean:87); so λ_k is constant on components
(`historyParity_eq_of_connected` (MirrorCompression.lean:99)), equals natParity k on Γ_k
(`Certificate.gamma_label` (Propagation.lean:37)), satisfies the cell equation and vanishes at
unvisited cells. Fact 3: a cell passed once by Γ_k is exchanged by lap k iff its other arc carries
natParity(k + 1), by `Certificate.flip_law_fst` (Propagation.lean:50),
`Certificate.flip_law_snd` (Propagation.lean:59) and `natParity_succ` (Transport.lean:80). Fact 4:
tiles change exactly at exchanged cells (`tiling_lap` (Lap.lean:132)), and a cell is exchanged iff it
is passed twice, or once with odd symbol (`exchanged_iff` (Lap.lean:153)).

The three events. Let Y be any component of tiling σ_r not containing the axis edge (a non-origin
component) and p ∈ Y; Y persists at stage m if the component of p in tiling σ_m is Y.

- (a) Formation. θ(Y) is the least m ≤ r such that Y persists at every stage of [m, r]. If θ ≥ 1, lap
  θ − 1 created or re-formed Y; if θ = 0, Y is a component of the blank tiling that persisted
  throughout, and Y is called primordial.
- (b) Last contact. j with `LastContact` (ContactIndex.lean:47) blank r p j, a condition on the cells
  of Y (`Contact` (ContactIndex.lean:42)); j exists and is unique once a cell of Y is visited at r
  (`lastContact_of_visited` (ContactIndex.lean:147), `lastContact_unique` (ContactIndex.lean:132)).
  A contact during which no cell of Y is exchanged is a graze; a last contact is grazing, or
  re-forming when θ = j + 1.
- (c) Eligibility. For the free, line-avoiding K, the first eligible stage e is the least m ≤ r such
  that at every stage of [m, r] K persists, satisfies StageAnchorFree and avoids the line.

Order (PAPER DEDUCTION, Appendix 1): θ ≤ j + 1 ≤ e ≤ r. The first inequality is
`lastContact_component` (ContactPersistence.lean:98); e > j because a cell of K lies on Γ_j
(`lastContact_witness` (ContactIndex.lean:162)). θ = j + 1 exactly when lap j exchanges a cell of K;
otherwise the last contact is a graze and j ≡ θ (mod 2) (Theorem II). On [j + 1, r] the current
anchor Γ_m, the next anchor Γ_{m+1}, visitedness and line avoidance never fail on K
(`lastContact_untouched` (ContactPersistence.lean:79), `iter_visited` (Transport.lean:162), the
hypotheses at r); only the companion clause, `CompanionCell` (Companions.lean:41) of σ_{m+1}, can
fail, and only through the non-K arcs of cells of K: a K-arc on such a companion would make K that
companion, whose site lies on Γ_{m+1}, a later contact or, at m + 1 = r, a cell of Γ_r. Whether
e > j + 1 ever occurs is OPEN. No result of this section needs odd r, and no contact index is
assumed odd. Scope: (α) every non-origin component at every return; (β) no; (γ) single history.

## §2 Transport of the run constraints during persistence

Put χ_{σ,δ}(x) := [M(x) ∧ π_σ(x) = 1] + [B(x)], which is 0 or 1 by
`not_changeMask_of_both` (AdmissibleChange.lean:107). By `positionCount` (ChangeParityCount.lean:46)
and `positionCount_succ` (ChangeParityCount.lean:74) the count Q_H(σ, δ), that is
`columnChangeCount` (ChangeParityCount.lean:51) or `rowChangeCount` (ChangeParityCount.lean:57), is
Σ_{a<L} χ_{σ,δ}(H(a)), a natural number, and q_H is its parity:
`columnChangeParity` (ChangeParityCount.lean:62), `rowChangeParity` (ChangeParityCount.lean:66).

**Theorem I** (transport; PAPER DEDUCTION, Appendix 2). Let δ be any label function and m ≤ m′ stages
such that every cell at which δ is nonzero on some side lies in V_m and is untouched during laps m, …,
m′ − 1. Then for every maximal run H′ of V_{m′}, a `MaximalColumnRun` (VisitFluxRuns.lean:178) or a
`MaximalRowRun` (VisitFluxRuns.lean:183),

    Q_{H′}(σ_{m′}, δ) = Σ_{H ⊆ H′} Q_H(σ_m, δ)     (natural numbers; modulo 2: q_{H′} = Σ q_H),

the sum over the maximal runs H of V_m in the same row or column that lie in H′. Scope: (α) every such
δ and pair of stages; (β) no; (γ) single history.

Application. For the last contact j of K and m ∈ (j, r], every cell of K ∪ ςK keeps its symbol
(`lastContact_untouchedDuring` (ContactPersistence.lean:87), `iter_symbol` (Transport.lean:132),
`lapIter_add` (DecisionDomains.lean:32)) and its four labels
(`lastContact_counters` (ContactPersistence.lean:115)); K and ςK persist, so δ_K = pairChange σ_m p,
one function for all such m. The partner ςK has the same last contact, by
`gammaCell_reflect` (ReflectionLabels.lean:175), `connected_reflect` (Reflection.lean:219) and
`lapIter_reflect` (ReflectionLap.lean:128). The supporting cells are visited at every m ∈ (j, r], and
V_{m+1} = V_m ∪ cells(Γ_m) (`visitedIter_succ'` (Returns.lean:117), `lapVisited` (Lap.lean:88))
grows only outside them: runs lengthen at their ends, merge, and a column run becomes self-mirror once
it reaches rows 0 and −1. A new cell contributes 0 because δ_K vanishes at all of its sides; no
equality of whole fields is used. A reflection-closed family of components is treated alike on the
stages after the latest last contact of its members.

The four questions (PAPER DEDUCTIONS from Theorem I). Write Z_m(δ) for the statement that
q_H(σ_m, δ) = 0 for every maximal row and column run H of V_m. (1) Earlier implies later:
Z_m(δ) ⟹ Z_{m′}(δ). (2) The converse is not supplied: Z_{m′}(δ) says only that every later run
contains an even number of earlier runs with q = 1, so, given Z_{m′}(δ), Z_m(δ) holds exactly when no
later run contains a positive even number of them; the preservation is one-way, not an invariance.
(3) Two violated earlier runs that merge cancel; whether this occurs at actual returns is OPEN. (4)
For reflection-invariant δ that is arc-constant for tiling σ_{m′}, an upper column run that joins its
mirror lies in a self-mirror run, whose Q is even by the pairing argument of 3.4 of the corrected
report; that argument uses these two properties of δ and the reflection invariance of σ_{m′} and
V_{m′} (`lapIter_reflect` (ReflectionLap.lean:128), `visitedIter_reflect` (ReflectionLap.lean:132)),
not membership in B. The old equation leaves the list, and whether it follows from the remaining
equations is not shown.
What does transport: for upper K with all cells visited at m, the upper row runs of V_m partition
cells(K), so the number of violated upper row runs is congruent to |Def_m(K)| modulo 2 (§3), which is
constant on (j, r].

Eligibility is kept apart. At intermediate stages δ_K is known only to be arc-constant and
cross-consistent for tiling σ_m and zero at unvisited cells; this gives the mod-4 reading of
`column_change_sum_emod_four` (ChangeParityCount.lean:215) with its explicit hypotheses, and
membership in `AdmissibleChange` (AdmissibleChange.lean:63) at m is never used.

## §3 What the actual lap transition imposes

**Lemmas 1–3** (PAPER DEDUCTIONS, Appendix 1). Lemma 1: a component of tiling σ_m not containing the
axis edge shares no half-edge with Γ_m. Lemma 2: a component no cell of which is exchanged by lap m is
the same component at stages m and m + 1. Lemma 3 (confinement of re-formed components, on the pattern
of `onGamma_lap_confined` (Companions.lean:93)): for any field σ and a half-edge q₀ at a cell exchanged
by its lap, every half-edge connected to q₀ in the tiling of `lapSymbols` (Lap.lean:84) σ lies on the
origin component of σ or on a companion attached by that lap (`OnCompanion` (Companions.lean:34)), and
one of them lies on the origin component (Lemma 3′). Scope: (α) every field and lap; (β) no; (γ) every
lap of the actual history.

**Theorem II** (formation law; PAPER DEDUCTION, Appendix 1). At every return r, for every non-origin
component Y of tiling σ_r: (1) during [θ, r) no half-edge of Y lies on an origin curve, so λ_r = λ_θ
on Y; (2) if θ ≥ 1, lap θ − 1 exchanges a cell of Y, and Y is assembled from pieces of Γ_{θ−1} and of
companions attached by that lap, joined at any number of exchanged cells; (3) λ_r(Y) = natParity θ(Y);
(4) a contact of Y at a lap m ∈ [θ, r) is a graze, each contact cell is passed once, through its non-Y
arc, with even symbol before the lap, and m ≡ θ (mod 2); (5) every cell x off Γ_r has
π_r(x) = natParity(θ(Y₁) + θ(Y₂)), Y₁ and Y₂ being the components of its two arcs. Hence the last
contact of K is re-forming (j = θ − 1) or a graze at a lap j ≡ θ, and at a grazing last contact the
old Γ_j arc of each contact cell lies, after the lap, on a component other than Γ_{j+1} that passes a
cell exchanged by lap j. Scope: (α) every non-origin component at every return; (β) no; (γ) single
history. The uniform phase behind (4) is the phase rule [F14] of the frontier-history report (its
lines 315–323, scratch-checked there), re-derived here from Fact 3.

**Proposition III** (even cells). Def_m(K) := {x ∈ cells(K) : π_m(x) = 0}. A cell passed by lap k is
even after it exactly when lap k exchanged it (`exchanged_single_iff` (Lap.lean:167) and
`Certificate.h1` (Realisation.lean:213)), so at every stage m at which all cells of K are visited (every
m ∈ (j, r]), Def_m(K) is the set of cells of K whose last visit before m exchanged them. By Theorem
II(4) such a visit was at or before lap θ − 1, and every graze removes its contact cells from Def. For
m ∈ (j, r] and every upper maximal run H of V_m, q_H(σ_m, δ_K) ≡ |Def_m(K) ∩ H| (mod 2): Proposition
6.1 of the corrected report rewritten with the even mask count, by
`column_label_balance_of_zero_boundary` (ChangeLabelBalance.lean:125) and
`entryLabelSum_eq_mask_add_two_both` (ChangeParityCount.lean:91). The congruence is a REFORMULATION;
the description of Def is a PAPER DEDUCTION (Appendix 3). Scope: (α) every K ∈ Up_r at every return;
(β) no; (γ) certified alternatives at an actual return.

At the last contact, cell by cell (PAPER DEDUCTION, Appendix 1). At a re-forming last contact each
exchanged contact cell is even, all four of its sides carrying natParity(j + 1) by
`Certificate.exchanged_uniform` (Propagation.lean:68), and each unexchanged contact cell is odd with K
holding its old Γ_j arc; the other cells keep their symbols. At a grazing last contact no contact cell
is exchanged; each is odd afterwards, and K holds its non-Γ_j arc. So the contact cells in Def_r(K)
are the cells of K exchanged by lap j in the first case, and there are none in the second.

**Theorem IV** (forced violation on a class; PAPER DEDUCTION, Appendix 3). Let K ∈ Up_r have a
re-forming last contact j, every cell of K on Γ_j and an odd number of cells of K exchanged by lap j.
Then for every m ∈ (j, r] some upper maximal row run H of V_m has q_H(σ_m, δ_K) = 1; in particular
δ_K violates Z_r. Scope: (α) the stated class at every return; (β) no; (γ) a certified single-pair
alternative at an actual return. The class is CONDITIONAL: EXISTENCE NOT PROVED. Sums
δ_K + δ_{K′} + … are not excluded.

**Theorem V** (primordial survivors; PAPER DEDUCTION, Appendix 3). Let Prim_r := {K ∈ Up_r : θ(K) = 0}.
Every cell of a member K is grazed exactly once before r, carries the symbol 1 at r and has exactly one
arc on K, and distinct members of Prim_r ∪ ςPrim_r share no cell. Hence for every z ∈ F₂^{Prim_r} the
change δ_z := Σ_K z_K δ_K lies in C_r, is nonzero if z ≠ 0, and satisfies every row and column run
equation of V_r, every even half-column equation of the corrected report and (Cor) (§4): the δ_z form
a linear subspace of C_r that lies in Z_r. Scope: (α) every return, the class Prim_r; (β) not needed
(it matters at odd r); (γ) certified alternatives at an actual return. CONDITIONAL on Prim_r ≠ ∅ at an
odd return: EXISTENCE NOT PROVED.

**Proposition VI** (a two-lap instance; PAPER DEDUCTION, Appendix 3). Here K is any non-origin
component of tiling σ_{j+1} that avoids the line. Let lap j exchange exactly one cell x₀ of K, a cell
it passes twice, and let the arc of x₀ not on K lie on Γ_{j+1}. Then lap j + 1 grazes K at x₀ only; K
persists, with all its cells odd, at every stage m ≥ j + 2 reached before its next contact, and at
each such stage the sum of the indicators of K and ςK satisfies every run equation of V_m and every
even half-column equation; if K is moreover free at m, δ_K ∈ C_m ∩ Z_m. Scope: (α) the stated class;
(β) no; (γ) certified alternatives at actual returns. CONDITIONAL: EXISTENCE NOT PROVED.

The key questions of item 5. (i) Actual formation forces a nonzero run constraint on the class of
Theorem IV, and not in general: no law found controls how the cells exchanged at the formation lap
and the earlier-exchanged cells of K are distributed over the upper runs. (ii) Forced satisfaction of
every run constraint by a family holds on Prim_r (Theorem V), where no formation lap occurs; at a
re-forming last contact Def_r(K) contains the cells of K exchanged by lap j, and survival of the single
pair needs |Def_r(K) ∩ H| even for every upper run H, which nothing forces. (iii) Survival transports
forward over contact-free stretches (Theorem I) and holds for the members of Prim_r at every return r;
the violation of Theorem IV transports through the parity of violated upper row runs; across a graze
the q-values change by the number of grazed cells in each run (Appendix 2), so the formula carries
neither satisfaction nor a single violation across a graze. (iv) The uncontrolled datum: for each cell
of K, whether its last visit exchanged it, which by Theorem II(5) is whether the component across it
was formed at a stage of the same parity as θ(K), and the number of such cells in each upper run.

## §4 The connection to determination

Zero forcing. Theorem IV excludes the single pairs of its class; for sums it supplies no hypothesis
of the zero-forcing results 5.1–5.4 of the corrected report, and no elimination order, private run,
rank condition or unequal outer labels is assumed: by Theorem II(3) the cap coefficient of that
report's Lemma 5.3 is natParity(θ(Y₁) + θ(Y₂)) for the two outer components Y₁, Y₂ of the cap, which
no result supplies. The blank-history theorems supply to Theorem IV only the dynamics (Theorem II and
the persistence results); its three class hypotheses are supplied by no theorem. Theorem V gives
(ZF_r) ⟹ Prim_r = ∅ (PAPER DEDUCTION).

**Proposition VII** (the corner condition (Cor); PAPER DEDUCTION, Appendix 4, from the KERNEL-CHECKED
`blank_corner_symbol` (BlankReturnCorners.lean:115), `flip0_val_sub` (ChangeSymbols.lean:40),
`changedField_of` (AdmissibleChange.lean:111) and `rotorOf_changedField` (AdmissibleChange.lean:132)).
If δ is arc-constant, cross-consistent and zero at unvisited cells, and nonzero at a side of a corner
cell (`IsCornerCell` (CornerCells.lean:28)) of V_r, then no return k has V_k = V_r and
σ_k = `changedField` (AdmissibleChange.lean:82) σ_r δ: at a corner cell δ can be nonzero only on the
inward arc, the changed symbol is then `flip0` (ComponentToggle.lean:62) of 1 or 2, that is 0 or 3,
and every corner of V_k carries 1 or 2. By `returns_field` (ReflectionReturns.lean:92), for returns
i < j with V_i = V_j and equal rotor fields (no oddness, no record) λ_i + λ_j vanishes on every
component through a corner cell of V_i; this also follows from
`corner_avoidance` (CornerAvoidance.lean:87). (Cor) is the condition that δ vanishes at every side of
every corner cell of V_r; in the variables it reads z_K = 0 for every free K through a corner cell, a
linear condition beside Z_r and the even half-columns, for the actual-collision target. Like
`column_run_excludes_changed_return` (CollisionRunConstraints.lean:148), the exclusion concerns only
alternatives with the same visited set. Scope: (α) every return and every such δ, respectively every
such pair; (β) no; (γ) a certified alternative against all actual returns, respectively two actual
returns.

Survivors. The changes δ_z of Theorem V are nonzero (`pairChange_self` (SymmetricPair.lean:188) and
disjoint supports), admissible (`pairChange_admissible` (SymmetricPair.lean:164),
`AdmissibleChange.add` (AdmissibleChange.lean:154)), reflection-invariant
(`pairChange_reflect` (SymmetricPair.lean:156)) and line-vanishing
(`pairChange_zero_of_meetsLine` (SymmetricPair.lean:265)); they satisfy every row and column run
equation of V_r, upper, lower and self-mirror; the even half-column equations of the corrected
report's §7 and A.7: SATISFIED, for every column u and every L with (u, L) unvisited; (Cor):
SATISFIED, no primordial free component passing a corner of V_r; the further necessary conditions
that involve a second return or the laps after r — N2 and N3 of docs/m6_planar_enclosure_report.md
(its lines 136–138) and those of the collision-paper and frontier-history reports: NOT ANALYSED. The
two-lap instance satisfies Z and the even half-columns; (Cor) holds for j odd and is not analysed for
j even. For neither is occurrence at an actual odd return proved: EXISTENCE NOT PROVED. They are
certified alternatives at an actual return, not second returns; in the words of the commission's
record, line 152: "A nonzero class-C survivor at an actual return would refute the proposed universal
zero-forcing property at that return. It would not by itself refute OddBlankReturnDataInjective."

The two targets. Excluding every certified alternative, the stronger sufficient target, fails at any
odd r with Prim_r ≠ ∅, even with Z_r, the even half-columns and (Cor) together. Excluding actual
collisions is untouched by Theorem V. At a collision r < s, with θ_r(K) and θ_s(K) the formation
stages relative to r and to s, Theorem II(3) gives z_K = natParity θ_r(K) + natParity θ_s(K): the
comparison (U) of the frontier-history report (its lines 94–100) in other words, which that report's
[F15] shows equivalent, when quantified over its frontier witnesses, to
`OddBlankReturnDataInjective` (ReturnDataInjectivity.lean:47); it is not presented as a new invariant.
Both members of a collision satisfy the run law, so their difference always satisfies Z_r; by
themselves the run constraints bear on determination only through (ZF), a statement about the base
return alone.

## §5 Circularities and earlier routes

No fixed component is assumed to survive a contact: survival is Theorem II(4), derived, and a
re-forming contact is a re-formation. No last-contact index or parity is inferred from current data:
Theorem II relates the label to the historical θ, and neither θ nor j is computed from the state at r.
No historical values are equated because endpoint records agree; the restatement of (U) is not used as
an invariant. No corner is deleted and no corner bound is moved to an interior boundary: (Cor) uses
only corners of the actual V_r and the components through them. Neither transducer correctness nor a
claim that unavailable inputs cannot be inferred on R is used. All return times and indices are those
of the blank start. The frontier results enter with their hypotheses: the phase rule is re-derived,
and (U) is not reproduced as a result. The corner results add restrictions, exhibited here: (Cor); the
label of the component through the inward arc of a corner of V_k equals the corner's symbol parity, 1
under a left rotor and 0 under a right one, by
`blank_corner_parity_of_rotor` (BlankReturnCorners.lean:142); so by Theorem II(3) its formation stage,
when it is not the origin component, has that parity; and no primordial free component passes a corner
of V_r. The detached-loop scenario is not assumed: Lemma 3 describes every re-formed component, with
any number of exchange sites.

## §6 Outcome

- **A** (limited: a quantified class, single pairs): Theorem IV excludes the single pairs of its
  class, no member of which is shown to occur (EXISTENCE NOT PROVED); Proposition VII gives linear
  zeros for the actual-collision target, its pair form being the kernel-checked corner avoidance read
  in labels. Neither gives zero forcing for sums.
- **B** (conditional): Theorem V and Proposition VI, with every required property proved; occurrence
  at an actual odd return: EXISTENCE NOT PROVED.
- **C**: the formation law (Lemmas 1–3, Theorem II), the transport laws (Theorem I and its graze
  form) and the even-cell description of the single-pair constraints (Proposition III). First
  remaining unsupported implication: (ZF_r) at every odd r; for a single pair it is the statement
  that some upper run contains an odd number of cells of K whose last visit exchanged them. Theorem V
  shows that (ZF_r) requires Prim_r = ∅. (ZF) is not weaker than the determination problem: by
  Theorem 5.6 of the corrected report (an EARLIER PAPER CLAIM whose steps are kernel-checked) it
  implies OddBlankReturnDataInjective, and nothing shows the converse.
- **D**: the lap dynamics fix each cell's last-exchange bit, equivalently the parity of the
  neighbouring component's formation stage relative to θ(K), but no law found fixes their
  distribution over runs or the mixed terms; at collisions the formation law returns the known
  equivalence of (U) with injectivity.

UNSUCCESSFUL APPROACHES: a per-run parity law for the cells exchanged at a formation lap; a parity for
|Def_r(K)|, which is congruent modulo 2 to the number of cells with both arcs on K plus the sum of the
labels λ_r of the components across the one-arc cells, and is fixed by no result (no parity is
available for the number of cells two components share); transport of a single violated equation
through merging; a forced survivor family among the components re-formed by one lap, which may share
exchanged cells. Recommendation (one): no Lean formalisation of this route. The one specific missing
lemma is the occurrence statement: whether some odd return r has a component in Up_r with no even
cell and no corner cell of V_r (every member of Prim_r is one). If it holds at some odd r, (ZF_r)
fails there even with the even half-columns and (Cor) added, so zero forcing from these three families
of constraints is unavailable at that return; if it fails at every odd r, Theorem V is vacuous at odd
returns and the remaining obstruction is the distribution of last-exchanged cells over runs. Its status
is OPEN; no further task is started.

## Hypothesis table

K-C: kernel-checked inputs; PD: paper deduction; ENP: EXISTENCE NOT PROVED; SH: the single actual
history; CA: a certified alternative at an actual return; TR: two actual returns.

| Result | Hypotheses | (α) | (β) | (γ) | Status |
|---|---|---|---|---|---|
| Lemmas 1–3 | a field; q₀ at a cell exchanged by its lap | every lap | no | SH | PD on K-C |
| Theorem II | a non-origin component of tiling σ_r | every one, every r | no | SH | PD on K-C |
| event order | K free and off the line at r | every such K | no | SH | PD; e = j + 1 OPEN |
| Theorem I | δ supported in V_m, untouched on [m, m′) | every δ | no | SH | PD |
| questions (1)–(4) | Theorem I; for (4) δ∘ς = δ, arc-constant | every δ | no | SH | PD; merges OPEN |
| Proposition III | K ∈ Up_r; m ∈ (j, r] | every K | no | CA | PD; REFORMULATION part |
| Theorem IV | re-forming; cells(K) ⊆ cells(Γ_j); odd count | the class | no | CA | PD; class ENP |
| Theorem V | K ∈ Prim_r | Prim_r | no | CA | PD; Prim_r ≠ ∅ ENP |
| VI | x₀ doubly passed, sole exchange; non-K arc on Γ_{j+1}; off line | the class | no | CA | PD; ENP |
| VII, exclusion | δ arc/cross/unvisited; nonzero at a corner | every δ | no | CA | PD on K-C |
| VII, pairs | i < j, V_i = V_j, equal rotor fields | every pair | no | TR | PD; pair assumed |
| (ZF_r) ⟹ Prim_r = ∅ | Theorem V | odd r | no | CA | PD |
| (U) restated | a collision r < s | every pair | yes | TR | REFORMULATION |

## Appendices

### Appendix 1 — Confinement, formation law and the last contact

Lemma 1: Γ_m is the component of the axis edge (`OnGamma` (Lap.lean:27)), and components are classes
of an equivalence (`curve_equivalence` (TilingConnectivity.lean:18)). Lemma 2: if no cell of the
component is exchanged, the two tilings agree on its cells (`tiling_lap_of_not` (Lap.lean:143)), and
`connected_iff_of_agree` (ContactPersistence.lean:47) transfers it in either direction.

Lemma 3. Call q covered if it lies on Γ(σ) or on a companion attached by the lap of σ. Every half-edge
at an exchanged cell c is covered: if c is passed twice, all its sides are on Γ(σ)
(`visitCount_two_iff` (Lap.lean:200)); if once, each side off Γ(σ) lies on the companion attached at c
(`site_sides` (Companions.lean:78)). Along a connection in the new tiling a segment step keeps
coverage (`onGamma_cross` (Lap.lean:31), `onCompanion_cross` (Companions.lean:51)); a tile-arc step at
an exchanged cell ends at an exchanged cell; at an unexchanged cell the tile is unchanged, and
`onGamma_mate` (Lap.lean:49) and `onCompanion_mate` (Companions.lean:61) apply. Lemma 3′: if c is
passed twice, q₀ is on Γ(σ); if once and q₀ = ⟨c, s⟩ is off Γ(σ), the new partner of s is neither s
(`Tile.mate_ne` (TruchetTiles.lean:22)) nor the old partner
(`Tile.switch_partner_distinct` (TruchetTiles.lean:30)), so it is a side of the other old arc, the
arc on Γ(σ) (`visitCount_one_iff` (Lap.lean:221); each arc carries one entry side).

Theorem II. (1) For m ∈ [θ, r), Y persists at m and does not contain the axis edge, so Lemma 1 applies
and Fact 1 leaves its labels unchanged. (2) If lap θ − 1 exchanged no cell of Y, Lemma 2 would make Y
persist at θ − 1, against minimality; Lemma 3 at an exchanged cell of Y gives the assembly, and Lemma
3′ a half-edge of Γ_{θ−1} in Y. (3) There λ_θ = natParity(θ − 1) + 1 = natParity θ by Facts 1, 2 and
`natParity_succ` (Transport.lean:80), and λ_θ is constant on Y; with (1), λ_r(Y) = natParity θ. If
θ = 0, λ_r = λ_0 = 0 on Y by (1) and `historyParity_zero_at_start` (AxisZero.lean:67). (4) If lap
m ∈ [θ, r) exchanged a cell of Y, Lemma 3′ applied to Y as the component at stage m + 1 would put a
half-edge of Γ_m into Y, against (1). So a contact cell is passed once (a double pass exchanges,
`exchanged_iff` (Lap.lean:153)), through its non-Y arc by (1), without exchange, hence with even symbol
before the lap (`exchanged_single_iff` (Lap.lean:167)); by Fact 3, λ_m(Y) ≠ natParity(m + 1), so
natParity m = λ_m(Y) = natParity θ. (5) The cell equation of Fact 2 at a cell off Γ_r, both of whose
arcs lie on non-origin components, and (3). The last contact: lap θ − 1 passes the exchanged cell
(`not_exchanged_of_zero` (Lap.lean:176)), so j ≥ θ − 1, and j ≥ θ is a graze with j ≡ θ by (4). This
agrees with `lastContact_historyParity` (ContactParity.lean:191): the value
`contactValue` (ContactParity.lean:151) is natParity(j + 1) = natParity θ at a re-forming last contact
and natParity j = natParity θ at a grazing one. The detaching lap: at a grazing last contact the
component, at stage j + 1, of the old Γ_j arc of a contact cell is not Γ_{j+1}, since no cell of K lies
on Γ_{j+1} (by the last contact if j + 1 < r, by StageAnchorFree at r if j + 1 = r); if it passed no
exchanged cell, Lemma 2 would make it Γ_j, which contains the axis edge, hence equal to Γ_{j+1}.

Cells at the last contact. At a re-forming last contact an exchanged contact cell is even after the
lap (Appendix 3), all its sides carrying natParity(j + 1) by
`Certificate.exchanged_uniform` (Propagation.lean:68). An unexchanged contact cell is passed once and
odd after the lap; at stage j + 1 its old Γ_j arc carries natParity(j + 1) and its other arc
natParity j, while λ_{j+1}(K) = natParity(j + 1) by Theorem II(3), so K holds the old Γ_j arc and no
other. At a grazing last contact no contact cell is exchanged by Theorem II(4), K lies on its non-Γ_j
arc, and the cell is odd after the lap. Event (c): for m ∈ [j + 1, r − 1], a half-edge of K on a
companion attached by lap m + 1 would make K that companion (K persists at m + 1), whose site is a
cell of Γ_{m+1}: a contact after j, or at m + 1 = r a cell of Γ_r; the current and next anchors never
meet the cells of K on [j + 1, r], by the last contact and StageAnchorFree at r. No lemma read
excludes the companion clause at intermediate stages:
`ComponentCertificate` (RequestLocalisation.lean:73) concerns laps r, r + 1, r + 2 of a fixed return.

### Appendix 2 — Transport

Theorem I. Off the support χ_{σ_m,δ} and χ_{σ_{m′},δ} vanish; on it σ_{m′} = σ_m, by
`iter_symbol` (Transport.lean:132) with `UntouchedDuring` (Transport.lean:109) and
`lapIter_add` (DecisionDomains.lean:32). V_m ⊆ V_{m′} by `lapVisited` (Lap.lean:88). In
H′ = (H′(0), …, H′(L′ − 1)) the positions a with H′(a) ∈ V_m form maximal blocks of consecutive
positions; each block is a maximal run of V_m, its two neighbours being unvisited at m by the
maximality of the block or as bounding cells of H′, unvisited at m′ and hence at m. The blocks are
disjoint, lie in H′ and cover H′ ∩ V_m, and every maximal run of V_m in that line meeting H′ is a
block. The positions outside V_m carry weight 0, the support lying in V_m. Summing χ over H′ gives
the formula; the four questions read it modulo 2, and question (4) adds that a self-mirror column run
has even Q for every reflection-invariant δ that is arc-constant for the tiling of the stage (the
pairing of 3.4 of the corrected report: its cells pair off as {x, ςx} with equal weights).

Graze form (Theorem I′). Let K persist on [θ, r] and θ ≤ m ≤ r. For every maximal run H of V_r,
Q_H(σ_r, δ_K) is Σ_{H₀ ⊆ H} Q_{H₀}(σ_m, δ_K) plus the number of cells of K ∪ ςK in H grazed at a lap
in [m, r). A cell is grazed at most once in [θ, r), being odd afterwards while a further contact needs
an even symbol (Theorem II(4)); a grazed cell has weight 0 before (one arc on the pair, even) and 1
after; a supporting cell outside V_m becomes visited only by a graze in [m, r), by Theorem II(4) and
`visitedIter_succ'` (Returns.lean:117); the other cells are untouched and keep their weights.

### Appendix 3 — Even cells, Theorems IV and V, Proposition VI

One lap. A cell passed twice is exchanged and stays even (`Certificate.h1` (Realisation.lean:213)); a
cell passed once changes parity and is exchanged iff it was odd, by
`exchanged_single_iff` (Lap.lean:167); so after the lap it is even iff exchanged, and it keeps that
parity until its next visit (`iter_symbol` (Transport.lean:132)).

Proposition III. For m ∈ (j, r], 1_K = memInd σ_m p is cross-consistent
(`memInd_cross` (ComponentToggle.lean:174)) and arc-constant
(`memInd_internal` (ComponentToggle.lean:180)), and it vanishes at the bounding cells of every maximal
run of V_m; `column_label_balance_of_zero_boundary` (ChangeLabelBalance.lean:125), for rows
`row_label_balance_of_zero_boundary` (ChangeLabelBalance.lean:132), with
`entryLabelSum_eq_mask_add_two_both` (ChangeParityCount.lean:91), read modulo 2, makes the number of
cells of H with exactly one arc on K even. A cell with both arcs on K is even (cell equation) and
counts 1; a one-arc cell counts [π = 1]. Hence Q_H ≡ #(even one-arc cells) + #(both-arc cells) =
|Def_m(K) ∩ H|; on upper runs only K occurs. With all cells of K visited at m and in rows ≥ 0, the
maximal upper row runs of V_m partition cells(K), so the number of violated upper row runs is
congruent to |Def_m(K)| modulo 2.

Theorem IV. For m ∈ (j, r] every cell of K is a contact cell of lap j, visited at m and untouched by
laps j + 1, …, m − 1, and by Appendix 1 it is even exactly when lap j exchanged it. So Def_m(K) is the
set of cells of K exchanged by lap j, of odd size, and the parity count gives a violated upper row run.

Theorem V. Let K ∈ Prim_r and x a cell of K. As x is visited at r, some lap k < r passes x
(`visited_gammaCells` (ContactIndex.lean:64)); by Theorem II(4) with θ = 0 every such lap grazes K,
passes x once through its non-K arc and finds x even. x starts with the symbol 0
(`blank` (Returns.lean:44)) and changes only at these laps, by 1 (`lapSymbols` (Lap.lean:84)), so after
the first it is odd and no second one can occur: σ_r(x) = 1. The tile at x never changes, and the
non-K arc carried a half-edge of Γ_k, which is not in K by Theorem II(1), so x has exactly one arc on
K. ςK is primordial too (reflection) and lies in the other half-plane. Two different members of
Prim_r ∪ ςPrim_r share no cell: a shared cell would carry an arc of each, and at its contact one of
these arcs would lie on an origin curve, against Theorem II(1). The summands of δ_z have cell-disjoint
supports, so at each cell δ_z is 1 on at most one arc and χ_{σ_r,δ_z} = Σ_K z_K χ_{σ_r,δ_K}; every
supporting cell is odd and none has both arcs changed, so Q_H(σ_r, δ_z) is the number of mask cells in
H, a sum of counts of one-arc cells of single members, each even by the balance above. Even
half-columns: on (u, 0), …, (u, L − 1) with (u, L) unvisited the same count is even, each member's
indicator being zero at both ends: at ⟨(u, 0), south⟩, which is `axisHalfEdge` (AxisEdges.lean:40) u
and lies on the mirror line (`onMirrorLine_axisHalfEdge` (AxisEdges.lean:65)), hence on no member, and
at ⟨(u, L), south⟩, a half-edge of an unvisited cell. (Cor): a free component meets a
corner cell of V_r only on its inward arc (Appendix 4), so the cell's symbol parity is the label of
that component, 0 for a primordial one, against σ_r = 1. Nonzero: δ_z is 1 at p whenever z_K = 1
(`pairChange_self` (SymmetricPair.lean:188)).

Proposition VI. By the induction of Lemma 3, with no cell of K passed once and exchanged, every
half-edge of K lies on Γ_j. Every cell w ≠ x₀ of K is passed once, unexchanged and odd after lap j, its
other arc carrying natParity j, while Γ_{j+1}, which is not K, carries natParity(j + 1) at stage j + 1
(Fact 2); so lap j + 1 meets the cells of K only at x₀, through its other arc, passes it once and finds
it even (lap j exchanged it), hence does not exchange it. K persists at j + 2 (Lemma 2) with every cell
odd and with one arc on K, and so on until its next contact. Its cells, all on Γ_j, are visited from
stage j + 1 on; K avoiding the line, K and ςK share no cell; and the balance gives q = 0 on every
maximal run and every half-column as for Theorem V. At a corner on the inward arc of K the parity
would be λ(K) = natParity(j + 1), which is 0 for odd j.

### Appendix 4 — Corners

At a corner cell c of V_k with absent neighbours on the adjacent sides s and t, each tile either pairs
s with t or pairs s with the side opposite t (a closed table over the two tiles and the four adjacent
pairs). The half-edge on side s is cross-consistent with a half-edge of the unvisited cell beyond s,
so an arc containing s or t lies on a component through an unvisited cell; there every δ that is
cross-consistent, arc-constant and zero at unvisited cells vanishes, and λ_k = 0 by Fact 2. If the
tile pairs s with t, the other (inward) arc alone can carry δ = 1; then c is a mask cell, and
`changedField_of` (AdmissibleChange.lean:111) gives at c the symbol flip0 of σ_r(c) ∈ {1, 2}
(`blank_corner_symbol` (BlankReturnCorners.lean:115)), which is 0 or 3 by the closed table
`flip0_val_sub` (ChangeSymbols.lean:40), while `rotorOf_changedField` (AdmissibleChange.lean:132)
keeps the rotor; a return k with that field and V_k = V_r would have a corner c with a symbol outside
{1, 2}. If the tile pairs s with the side opposite t, δ vanishes at all four sides. Pairs: λ_i + λ_j
is cross-consistent, arc-constant for the common tiling, by
`tiling_eq_of_rotor` (ChangeClassification.lean:74), and zero at unvisited cells, and
σ_j = changedField σ_i (λ_i + λ_j) by `returns_field` (ReflectionReturns.lean:92). Labels at a corner:
π_k(c) = λ_k(inward) + 0, which `blank_corner_parity_of_rotor` (BlankReturnCorners.lean:142) makes 1
for a left rotor and 0 for a right one; if the tile pairs s with the side opposite t, π_k(c) = 0 and
the rotor is right.

### Appendix 5 — Clarifications of earlier reports

The earlier reports are not edited. This appendix records, by party and by quotation (each checked
against the quotation table), the clarifications the commission asks for; its record, line 195:
"Record any necessary clarification in the new report, including that the earlier concrete-assignment
checks were not authorised by their commission."

(i) docs/m6_simultaneous_run_constraints_report.md, lines 507–509, give the orchestrating session's
account of its own work in that milestone: "Its disclosure: while preparing the sketch it mentally
checked one algebraic identity on three small abstract counter patterns (not states of the blank
history, not candidates, no walk stepped); no claim of the sketch rests on those checks." The appended
section says, at lines 650–651: "Those checks were outside the commission's prohibition on concrete
assignment evaluation." The commission of that milestone,
docs/m6_simultaneous_run_constraints_instruction_verbatim.md, has at line 24, in its list of things
not to do, "evaluate a concrete trajectory, return, symbol field, candidate, twin or label assignment"
and states at line 166: "Concrete lattice configurations, numerical return examples, evaluated
assignments and computational searches are not." Clarification: those checks were not authorised by
that commission, and the sentence at lines 650–651 is to be read in that sense. What that text says
rests on them is the last clause quoted from line 509 and, at lines 653–654, "No mathematical
conclusion is justified by those checks; the report relies on its symbolic derivations."

(ii) In the same file the orchestrating session's step is recorded at lines 670–673, "Its own check of
(c): it re-derived the printed polynomials of Systems 1 and 2 [...] set the fixed labels of both
systems to 0 in those polynomials and in the stated conditions, in its reasoning only [...] Nothing in
this section rests on that step.", and the subagent's at lines 676–677, "Derivations symbolic but one
step (logged 12:01:39): it set System 1's fixed labels to 0, against its brief; nothing rests on it."
In checking clarification (c), each thus set fixed labels of the A.6 systems to 0 in its reasoning.
Clarification: these were assignments of values to symbolic labels in a particular example, made
under a commission that authorised no concrete assignment evaluation, the record
docs/m6_simultaneous_run_constraints_corrections_instruction_verbatim.md, line 37: "No compiler,
verifier, solver, enumeration, empirical run, Golly run, trajectory evaluation, concrete assignment
evaluation, hand-tracing, extraction or Addendum 4 work is authorised." They were not authorised by
it. Item (ii) is included on the orchestrating session's reading of the plural in the commission's
sentence quoted above. What the earlier texts say rests on these steps is quoted above (the last
sentences of both passages); nothing beyond it is asserted. The conduct disclosures of the present
milestone are in the Provenance, separately by party.

### Appendix 6 — Citation details and discrepancies

Every Lean citation of this report was checked against the sources at the baseline, name and line (the
subagent's list by the subagent, the placed text by the orchestrating session); the earlier reports
are cited by path and line. Modules by section: §1 and Appendix 1 Returns, Transport,
DecisionDomains, Symbols, ComponentToggle, AxisIncidence, SymmetricPair, ContactParity, History, Lap,
Certificate, MirrorCompression, Propagation, ContactIndex, ContactPersistence, Companions,
TilingConnectivity, TruchetTiles, AxisZero, RequestLocalisation; §2 and Appendix 2 AdmissibleChange,
ChangeParityCount, VisitFluxRuns, ReflectionLabels, Reflection, ReflectionLap; §3 and Appendix 3
Realisation, ChangeLabelBalance, AxisEdges; §4 and Appendix 4 BlankReturnCorners, ChangeSymbols,
CornerCells, CornerAvoidance, ReflectionReturns, CollisionRunConstraints, ReturnDataInjectivity,
ChangeClassification. No discrepancy was found in the earlier reports read.

## Provenance

GMT (UTC), 2026-11-15; three items, separately attributed.

(1) The orchestrating session's: the commission (pasted 14:25:53) is recorded verbatim, with the
session's clock readings, in docs/m6_residual_run_dynamics_instruction_verbatim.md (205 lines, the last
199 the commission; sha256 dc061861340fd345c8c78c31a2e83353004fec84d4ebd649780d0a47c727c4fe), placed
14:29:26 on the branch created at 14:28:31, before any report or Lean source was read for this
milestone. It then read the corrected simultaneous report and ContactIndex, ContactPersistence,
ContactParity and Companions in full, parts of ten further modules, declaration lines of others, lines
14–124 of the frontier-history report and the section headings of seven earlier reports, and wrote a
sealed note and the brief, paper only; the subagent opened the note after its own first pass. The
session ran no compiler, verifier, solver or enumeration. Its disclosure: twice, in its reasoning only,
it stepped the first two laps of the blank history. Preparing the note (logged 14:46:13) and recalling
`allLeft_power_four` (FiniteSupport.lean:66), it reasoned that lap 0 passes four even cells without
exchange and that lap 1 then exchanges them, and stopped; during the review of the returned text
(logged 16:25:55) it restated the same two laps while weighing the occurrence question, and stopped.
This was hand-tracing, which the commission does not authorise. Nothing was written from it, and no
statement of the note, the brief or this report rests on it.

(2) The subagent's: read in full the corrected simultaneous and frontier-history reports, the
records of Appendix 5 and the modules cited outside item (1) (four in part: RequestLocalisation,
MirrorCompression, ChangeClassification, Realisation); in part the collision-paper (1–180, 482–529),
collision-constraints (1–181, 299–448) and corner-avoidance (1–90) reports. First pass read-only
15:36:30 (sha256 75337a53…980f); sealed note first listed 15:36:38; adopted after re-derivation: the
pure-loop exclusion (generalised as Theorem IV), the detaching lap, even cells, Proposition VI; added:
the primordial case. Ran: cite_check.py 15:48:08, quote_table_check.py 15:44:29 (exit 0), preservation
14:59:10–35, 15:52:51–15:53:15. No compiler, verifier, solver or enumeration was run; disclosed: before
15:36:30 a passing recollection of the blank tiling at return 0, stopped at once; nothing rests on it
(logged 16:02:43). Phase A failures: §6, two first-pass claims, a clock line (14:57:32); no refusal.
Conduct (one Bash call per message, the leading `cd`, `git -C`, `python3 -I`, the reading rules) is
audited by the orchestrating session from the transcript; this report makes no self-assessment of it.

(3) The orchestrating session's: the subagent returned the report as text (16:07:22) and wrote nothing
in the repository; the session placed this file at 16:32:58 and, after the stop described at the end of
this item, placed the present text. Checked before the first placement, by its own commands: the
repository state and the three hash lists (4,910 tracked files, 4,339 archive files, 1,514 untracked
files, all unchanged); the subagent's 126 submitted tool calls, by script, in two passes (no compiler,
verifier, solver or enumeration; no refused or failed call; its first pass hashed and made read-only
before the sealed note was named); every Lean citation, name and line, and the ten quotations, with the
two checkers; the statements of all cited declarations and the bodies of the main definitions, read
against each use. Re-derived on paper: the event order, Lemmas 1–3, Theorems I, I′, II, IV and V and
Propositions III, VI and VII. Read, not re-derived: the results of earlier reports cited as such
(Theorem 5.6, Lemma 5.3, A.7, [F15]). One statement of item (2) is not borne out by the transcript:
ChangeClassification was not opened; one search command displayed six of its declaration lines, the
cited line 74 among them. Changed in the returned text, in wording and hypotheses, no result added or
removed: the Status summary (neither class is shown to occur; 'a subspace of nonzero changes' and 'a
new corner condition' reworded; the list of labels made a paragraph of its own); §1, the parenthesis on
label functions, the half-column boundary zero and the citation of lastContact_unique; §2, Z_m defined
and questions (2) and (4) given their exact hypotheses; §3, 'a subspace of C_r ∩ Z_r' reworded in
Theorem V, Proposition VI stated for a non-origin, line-avoiding component and its proof completed
accordingly, key questions (ii) and (iii) made exact; §4, 'results 5.1–5.4', (Cor) stated as a
condition, N2 and N3 named among the conditions not analysed, the quantifier of [F15], 'by themselves';
§5, the origin-component exception; §6, outcome A stated as limited, the single-pair form of the open
implication and the last clause of the recommendation reworded; three rows of the hypothesis table;
Appendix 2, the hypothesis of the pairing; Appendix 3, the half-edge on the line named and cited;
Appendix 5, one clause and the last sentence; Appendix 6, the citation sentence and AxisEdges; here the
opening line and items (1) and (3). The stop: asked to commit, the subagent re-read the placed file and
stopped (17:12:03) with four objections and two precisions; its 30 further tool calls, audited as
before, staged and committed nothing. Each point was checked by the session and adopted in the
subagent's wording. Two concern the subagent's own text: the description of Def in Proposition III
holds at the stages at which every cell of K is visited, and in §6 Theorem V would be vacuous 'at odd
returns' only. Two concern changes that the session had made: the Proposition VI row of the table had
lost 'doubly passed', and the parenthesis of §1 claimed the two properties for every label function
instead of those to which an identity is applied. One corrects (β) in the last-but-one row of the
table. One concerns item (2), which is now the subagent's corrected account: the preservation times
were wrong (the files' creation and modification times confirm the corrected ones), and FiniteSupport,
cited only in item (1), was not read by it; its first run of the citation checker (15:43:06, exit 0) is
not listed there. Composed 16:32:48 for the first placement and 17:16:26 in the present form, the
second placement being the next command.

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the
orchestrating Claude Fable 5.2 session.

## Review clarification (2026-11-15, appended by the m6-all-odd-residual-occurrence milestone)

This section is appended at the author's review instruction, item 2 of the commission recorded in
docs/m6_all_odd_residual_occurrence_instruction_verbatim.md, lines 48–68; no line above its heading is
changed. Points (a) and (b) clarify how passages of the report above are to be read; they add no
theorem and withdraw none.

**(a) Scope of zero forcing.** The sentence at lines 274–276 reads: "Both members of a collision
satisfy the run law, so their difference always satisfies Z_r; by themselves the run constraints bear
on determination only through (ZF), a statement about the base return alone." Universal zero forcing
over class C is the sufficient route analysed by the current relaxation, in which an arbitrary change
of class C satisfying the constraint equations stands in for the difference of two actual returns:
(ZF) of docs/m6_simultaneous_run_constraints_report.md, lines 220–221 (at every odd r, every δ ∈ C_r
with Z_r(δ) is 0), which gives OddBlankReturnDataInjective by Theorem 5.6 there (lines 220–226), and
the zero forcing from three families of constraints at lines 323–325 above, where the even half-column
equations and (Cor) are added. That route is not the only possible use of the run constraints:
additional restrictions on the differences between actual returns could combine with those equations
to establish determination even at an odd return at which nonzero certified survivors exist. No
restriction that does so has been proved, in this report or in the corrected
simultaneous-run-constraints report.

**(b) Finite indexing of transport.** Let the later run be H′ in Theorem I and H in its graze form.
The sum Σ_{H ⊆ H′} in the display at line 104, which line 106 describes as "the sum over the maximal
runs H of V_m in the same row or column that lie in H′", and the sum Σ_{H₀ ⊆ H} of the graze form at
line 419 range over the nonempty maximal runs of V_m in the same row or column contained in the later
run. Equivalently, they range over the maximal blocks of consecutive positions of the later run whose
cells lie in V_m, used in Appendix 2 (lines 409–413): each block is a maximal run of V_m with
at least one cell, and a nonempty maximal run of V_m contained in the later run meets it and is
therefore a block. `MaximalColumnRun` (VisitFluxRuns.lean:178) and
`MaximalRowRun` (VisitFluxRuns.lean:183) permit length zero: with L = 0 they require only two
consecutive unvisited cells, and the run has no cell. Under an unrestricted reading of containment
for an empty cell set, every length-zero run of the line would lie in every later run, wherever its
two cells are, and every column and row has infinitely many at every stage, beyond the cutoffs of
`column_unvisited_cutoff_exists` (VisitFluxRuns.lean:102) and
`row_unvisited_cutoff_exists` (VisitFluxRuns.lean:115). Their counts are 0, as below, but none of
them is a block: the display is a finite sum, and that reading is not the intended finite indexing.
An empty later run is handled separately. Its count is 0 at every stage and for every label function:
`columnChangeCount` (ChangeParityCount.lean:51) and `rowChangeCount` (ChangeParityCount.lean:57) are
sums of two `positionCount` (ChangeParityCount.lean:46) terms over its positions, both 0 by
`positionCount_zero` (ChangeParityCount.lean:70). The sum is empty, hence 0, and the graze form's
extra term, the number of cells of K ∪ ςK in the run grazed at a lap in [m, r), is 0, the run having
no cell. So read, the statements are what the block proof of Appendix 2 establishes: lines 406–414
sum the weights over the positions of the later run, those outside V_m having weight 0 and the others
falling into the blocks; in the graze form the positions in V_m fall into blocks in the same way
(V_m ⊆ V_r), and its proof (lines 420–423) adds one for each grazed cell. The reading changes no
step of either proof and introduces no new mathematical assumption about the walk.

**Provenance of this section.** Written by a Claude Opus 5.5 subagent at max effort under a brief from
the orchestrating Claude Fable 5.2 session, and returned as text (2026-11-15 19:27:01 GMT). The session
appended it at 20:06:24 GMT with a first form of this paragraph. The subagent, asked to read the
section as it stood in the file before going on, found two false statements in that form of the
paragraph: a count of the sentences left out, and a sentence saying that nothing was run. The session
then replaced the appended section by the present text, in which (a) and (b) are as first appended and
only this paragraph differs; it composed the paragraph at 20:11:03 GMT and made the replacement in its
next command. The 51,347 bytes that precede this section are the report as committed at a9457f92
(sha256 db18d7c8f9c7951fe762508cc5e5b3c202f32cc33a1ac72a3d31a968fd5cc4ee), unchanged. The session
checked with its own commands the two quotations against the lines named and the eight Lean citations,
name and line, and read against the sources: lines 220–226 and 283–286 of the corrected
simultaneous-run-constraints report, the two run predicates, the two cutoff theorems, the counts, and
Appendix 2 and the graze form against the restricted reading. It changed two things in the returned
text: two closing sentences of (a), restatements of Proposition VII, of lines 283–286 of the corrected
report and of lines 193–200 and 258–260 above, which the subagent had offered for removal, are left
out; in (b) the words 'at every stage and for every label function' are added to the count of an empty
run. The meaning given in (a) to 'the current relaxation' is a reading of the instruction's phrase,
made by the subagent and shared by the session. Nothing was compiled for this section, and no verifier,
solver or enumeration was run. Both parties ran document and file checks: the citation and quotation
checkers (the subagent on its tables, the session on the text) and hash, comparison and Git status
commands; the session also ran its scripts for extracting, composing and auditing text.
