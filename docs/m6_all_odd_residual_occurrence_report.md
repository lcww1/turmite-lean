Whether an odd blank return contains an all-odd, corner-free residual component
(m6-all-odd-residual-occurrence)
================================================================================

**Status.** Mixed outcome (§5), C limited and D on occurrence: for every odd blank return and
every component that satisfies the target, of either label and either formation route, the
actual lap dynamics force a definite shape of history (O3–O8) but neither produce nor exclude
such a component. Proved for the actual history (PAPER DEDUCTIONS): contacts at laps of the
parity of the component's label only graze its even cells and the first contact at the other
parity ends it, so its last contact is a graze and no component with a re-forming last contact
or with a cell carrying both of its arcs satisfies the target; at an odd return exactly one
moving origin curve and exactly one of the companion and corner clauses carry content; and a
label-1 component meeting every clause except the oddness of the index at an even return meets
the whole target at the next return (that such a component exists at an even return: EXISTENCE
NOT PROVED). Occurrence of the target is neither proved nor excluded; the first unsupported
implication is (OC), an odd cell off the current origin curve at some stage of the blank
history, which the target implies and whose status is OPEN. PAPER-ONLY: nothing was compiled
and no verifier, solver or enumeration was run; conduct disclosures are in the Provenance.

Labels: KERNEL-CHECKED (a declaration at the baseline a9457f92, cited `name` (File.lean:N));
EARLIER PAPER RESULT (a passage of an earlier report, cited by path and line, re-checked where
used); PAPER DEDUCTION (new, complete, uncompiled; proofs in Appendix A); CONDITIONAL (with
EXISTENCE NOT PROVED when its hypothesis is an occurrence); REFORMULATION; UNSUCCESSFUL
APPROACH; OPEN; no CONJECTURE is advanced. Tags, per result (hypothesis table): (o) oddness of
the return index; (b) blankness of the start; (ρ) reflection invariance; (f) finiteness; (a)
the clauses of StageAnchorFree; scopes SH (the single actual history) and CA (a certified
alternative at an actual return). Every index belongs to the original blank start. Documents:
the record (docs/m6_all_odd_residual_occurrence_instruction_verbatim.md; its line n + 6 is the
commission's line n), the residual report (docs/m6_residual_run_dynamics_report.md; lines
1–620 unchanged, the review clarification at 621–689), the simultaneous report
(docs/m6_simultaneous_run_constraints_report.md) and the frontier report
(docs/m6_frontier_history_report.md). Notation: σ_k, V_k, λ_k, K, p, w and the class C as in the
commission; Γ_k, π_k (the parity of σ_k), θ(Y), graze, primordial, Def_m(K), Prim_r, Up_r, C_r,
Z_r, (ZF), (Cor), the non-K arc of a cell, Facts 1–4, Lemmas 1–3 and Theorems and Propositions
I–VII as in the residual report. New, with no other meaning in the reports quoted: Occ(r, p) and
its clauses Occ.1–Occ.5 (§1); end(Y) and the terminal phase (O3); (OC) and (DG) (§4); results
O1–O10. A cell of K is a cell carrying at least one half-edge of K, whatever its other arc does.

## §1 The occurrence question

For a half-edge p and a stage m, the component of p in `tiling` (Symbols.lean:37) σ_m is the set
of half-edges curve-connected to p; K is the component of p at the return r, where σ_r :=
`lapIter` (Transport.lean:57) r `blank` (Returns.lean:44), V_r :=
`visitedIter` (Transport.lean:61) r blank `emptyVisited` (Returns.lean:51) and λ_r :=
`historyParity` (DecisionDomains.lean:269) blank `blank_blockAligned` (Returns.lean:46) r. The
target is Occ(r, p): r is odd, and

- Occ.1 `StageAnchorFree` (ComponentToggle.lean:346) σ_r V_r p: every cell w of K is visited
  and is a cell neither of Γ_r, nor of Γ_{r+1}, nor of a companion attached by lap r + 1 (the
  four clauses of the definition; lapSymbols σ_r is σ_{r+1});
- Occ.2 ¬ `MeetsLine` (AxisIncidence.lean:48) (tiling σ_r) p: K avoids the mirror line;
- Occ.3 `AboveLine` (AxisEdges.lean:219) q for every half-edge q of K (the upper half-plane);
- Occ.4 the parity of σ_r(w) is 1 for every cell w of K (symbol 1 or 3);
- Occ.5 no cell of K is an `IsCornerCell` (CornerCells.lean:28) of V_r: no cell of K has two
  neighbours outside V_r on adjacent sides, in any of the four orientations.

Under Occ.2, Occ.3 is equivalent to `AboveLine` p, by the separation theorem
`aboveLine_iff_of_connected_not_meetsLine` (SymmetricPair.lean:92): AboveLine q ↔ AboveLine p
for every half-edge q of K. The existential statement is ∃ r ∃ p, Occ(r, p). Its exact negation:
for every odd r and every half-edge p, if Occ.1, Occ.2, Occ.3 and Occ.4 hold, some cell of K
is a corner cell of V_r; equivalently, at every odd return each half-edge fails one of the five.
The target is the statement that the residual report left open at lines 321–323: "The one specific
missing lemma is the occurrence statement: whether some odd return r has a component in Up_r with
no even cell and no corner cell of V_r (every member of Prim_r is one)." It is kept apart from five
other statements (the record, lines 94–98):

- an anchor-free component (Occ.1 alone, any index), which does not include the other clauses;
- a primordial anchor-free component: at an odd return with Occ.2 and Occ.3 it satisfies the
  target (O4 with Theorem V of the residual report), but the target also admits re-formed
  components and is not shown to imply a primordial one;
- existence at an even return: the index must be odd; O8 shows what an even-return instance
  gives at the next return;
- a certified alternative: the target gives one (§2), but a nonzero class-C change satisfying
  the constraints need not be the paired change of one all-odd, corner-free component (it may be
  supported on several components);
- two actual returns with equal permitted data: the target concerns one return and one component
  and neither gives nor needs a second return.

## §2 From occurrence to a surviving change

Let Occ(r, p) hold, ςK be the component of the reflected half-edge and δ_K :=
`pairChange` (SymmetricPair.lean:138) σ_r p. The six consequences (together O2), with their status:

1. One arc per cell (PAPER DEDUCTION on KERNEL-CHECKED facts, O1). Occ.4 alone gives that every
   cell of K is visited and carries exactly one arc of K (`OneArcOn` (ComponentToggle.lean:118)),
   the other arc carrying λ_r(K) + 1. Ingredients: the cell equation of the stage certificate
   (`Certificate` (Certificate.lean:35); `Certificate.cell_equation_arcs` (Certificate.lean:79)),
   its zero labels at unvisited cells, and constancy on components
   (`historyParity_eq_of_connected` (MirrorCompression.lean:99)).
2. The mirror (KERNEL-CHECKED steps). ςK ≠ K by `not_connected_reflect_of_not_meetsLine`
   (SymmetricPair.lean:105); ςK avoids the line, `meetsLine_reflect` (SymmetricPair.lean:52),
   and lies below it, `aboveLine_reflect` (SymmetricPair.lean:65) and the separation theorem,
   using the reflection invariance of σ_r and V_r (`lapIter_reflect` (ReflectionLap.lean:128),
   `visitedIter_reflect` (ReflectionLap.lean:132), `blank_reflInvariant` (ReflectionLap.lean:261),
   `emptyVisited_reflInvariant` (ReflectionLap.lean:142)). K and ςK share no cell.
3. The paired change (KERNEL-CHECKED): nonzero, `pairChange_self` (SymmetricPair.lean:188);
   admissible, `pairChange_admissible` (SymmetricPair.lean:164), from Occ.1 and the reflection
   invariances; reflection-invariant, `pairChange_reflect` (SymmetricPair.lean:156); zero on
   every component meeting the line, `pairChange_zero_of_meetsLine` (SymmetricPair.lean:265).
   So δ_K is a nonzero member of C_r.
4. The run equations (PAPER DEDUCTION; it is Proposition 6.2 of the simultaneous report, lines
   241–244, an EARLIER PAPER RESULT, for the class at hand). Every cell of K ∪ ςK is an odd cell
   at which δ_K is 1 on exactly one entry side, and δ_K vanishes on every other cell; so for
   every maximal run H the count Q_H (`columnChangeCount` (ChangeParityCount.lean:51),
   `rowChangeCount` (ChangeParityCount.lean:57)) is the number of these cells in H. The balance
   identities `column_run_label_balance` (ChangeLabelBalance.lean:164) and `row_run_label_balance`
   (ChangeLabelBalance.lean:168), read modulo 2 with `entryLabelSum_eq_mask_add_two_both`
   (ChangeParityCount.lean:91), make that number even: q_H = 0 on every maximal run, upper, lower
   or self-mirror. Their hypotheses: δ_K is cross-consistent and arc-constant for tiling σ_r (the
   fields of the admissible change) and vanishes at the two unvisited bounding cells of a
   `MaximalColumnRun` (VisitFluxRuns.lean:178) or `MaximalRowRun` (VisitFluxRuns.lean:183), which
   those theorems derive inside. No intermediate stage enters.
5. The even half-column equations (PAPER DEDUCTION). For every column u and every L with (u, L)
   unvisited at r, q = 0 on (u, 0), …, (u, L − 1). The boundary zeros: δ_K vanishes at ⟨(u, 0),
   south⟩ = `axisHalfEdge` (AxisEdges.lean:40) u, which lies on the mirror line
   (`onMirrorLine_axisHalfEdge` (AxisEdges.lean:65)), so that its component meets the line
   (`meetsLine_of_onLine` (AxisIncidence.lean:60)) and `pairChange_zero_of_meetsLine` applies;
   and at ⟨(u, L), south⟩, a half-edge of an unvisited cell. With these zeros,
   `column_label_balance_of_zero_boundary` (ChangeLabelBalance.lean:125) (cross-consistency and
   arc constancy for tiling σ_r) and the same count give an even number of supporting cells. This
   contains the equations of the simultaneous report (§7, lines 283–286; A.7, lines 448–462) for
   even u ≠ 0.
6. The corner condition (Cor) of Proposition VII of the residual report (PAPER DEDUCTION). No
   corner cell of V_r is a cell of K (Occ.5) or of ςK, because reflection maps corner cells of
   the reflection-invariant V_r to corner cells (`neighbour_reflect` (Reflection.lean:88),
   `reflectSide_opposite` (Reflection.lean:84), and a closed table of the four sides); so δ_K
   vanishes on every side of every corner cell (`pairChange_off` (SymmetricPair.lean:199)).

In Lean already: items 2 and 3, and the ingredients of the others. From earlier paper results:
item 4 (the simultaneous report's Proposition 6.2; the balance step of Theorem V of the residual
report, Appendix 3) and the setting of item 6 (Proposition VII). Made here: the assembly of
items 1, 4, 5 and 6 for an arbitrary target component. The record, line 117: "An occurrence
would refute universal zero forcing by these three constraint families at that return. It would
not establish a collision, refute OddBlankReturnDataInjective, or prove that every further
necessary collision condition is satisfied." Agreed, for the reasons above: δ_K is a nonzero
member of C_r satisfying Z_r, every even half-column equation and (Cor), so (ZF_r) and zero
forcing from the three families (the residual report, lines 323–325) fail at that return; its
changed field (`symmetric_alternative_of_not_meetsLine` (SymmetricPair.lean:282)) is a
certified alternative, not a return, so nothing follows about collisions, about
`OddBlankReturnDataInjective` (ReturnDataInjectivity.lean:47), or about the conditions that
involve a second return or the laps after r (the residual report, lines 258–260).

## §3 Actual occurrence or exclusion

The analysis follows the formation law (Theorem II of the residual report, lines 154–165) and
keeps three events apart: the formation stage θ(K), the last contact j (`LastContact`
(ContactIndex.lean:47), any `Contact` (ContactIndex.lean:42) being a lap that passes a cell of K)
and first eligibility e (residual report, lines 75–76); for a target component θ ≤ j < e ≤ r
and K is all-odd at every stage from j + 1 to r (O4).

### 3.1 The life law and the shape of a target's history

**O1** (PAPER DEDUCTION, A.1). For every stage m and every component K of tiling σ_m all of whose
cells are odd: every cell is visited at m, carries exactly one arc of K, and its non-K arc
carries λ_m(K) + 1.

**O3** (life law; PAPER DEDUCTION, A.2). Let Y be a component of tiling σ_m not containing the
axis edge, λ_m(Y) its label and end(Y) the first lap k ≥ m that exchanges a cell of Y (∞ if
none). For m ≤ k < end(Y), Y is still the component of its half-edges at stages k and k + 1 with
the same label, and a cell of Y lies on Γ_k only through its non-Y arc. If natParity k = λ_m(Y),
lap k passes exactly the even cells of Y with one arc on Y whose non-Y arc lies on Γ_k, each once
and without exchange (a graze); if natParity k = λ_m(Y) + 1, lap k passes no cell of Y.
Lap end(Y) has the parity λ_m(Y) + 1, passes only odd cells of Y, exchanges each, and Y is not
the component of its half-edges at stage end(Y) + 1.
Hence, before end(Y), odd cells of Y are never touched, each cell is grazed at most once and a cell
carrying both arcs of Y stays even; once every cell is odd (the terminal phase), no lap touches Y
until end(Y). Nothing is claimed about stages after end(Y) + 1.
O3 is Theorem II(4) of the
residual report (lines 158–159) read forward, with the end rule added. Tags: none of (o), (ρ),
(f), (a); (b) only through the stage certificate.

**O4** (PAPER DEDUCTION, A.3). For every return r and every component K of tiling σ_r not
containing the axis edge, with θ := θ(K): every cell of K is odd at r if and only if no cell
carries both arcs of K and every cell of K even at stage θ (Def_θ(K), cells then unvisited
included) has been grazed, exactly once, at a lap of the parity of θ in [θ, r); the cells odd at
θ are never touched on [θ, r). If so, λ_r(K) = natParity θ (Theorem II(3)), the last contact j is
a graze with θ ≤ j and natParity j = natParity θ, and K is in its terminal phase from stage j + 1.
Subclass exclusions (both labels): no component whose last contact re-forms it (j = θ − 1; the
class of Theorem IV of the residual report among them) and no component with a cell carrying
both of its arcs satisfies the target.

### 3.2 The primordial route (θ = 0)

At odd r the target components with θ = 0 are exactly the members of Prim_r: Theorem V of the
residual report (lines 193–200) shows that every member satisfies Occ.4 and Occ.5, and a target
component with θ = 0 is a member by definition. By O4 every cell was grazed exactly once at an
even lap (σ_0 = blank makes every cell even at stage 0); the label is 0, so by O6 the corner
clause is automatic (every neighbour of every cell is visited), the clauses with content are the
non-K arcs avoiding Γ_r and the companions of lap r + 1, and end(K), when finite, is an odd lap
≥ r + 4 (O7).
What existence would need: a component of the blank tiling every cell of which is grazed at even
laps before any odd lap touches it, followed by those two clauses at an odd return. No result
supplies or refutes this: occurrence on this route is OPEN. An absence of primordial target
components would not exclude the target: re-formed components remain.

### 3.3 Re-formed components (θ ≥ 1)

Lap θ − 1 forms K from pieces of Γ_{θ−1} and of companions attached by that lap (Lemma 3 of the
residual report). Its cells are of three kinds: the exchanged cells, exchanged by lap θ − 1 (even
at θ; there is at least one, by Theorem II(2)); the passed cells, passed once by that lap without
exchange (odd at θ; K holds the old Γ_{θ−1} arc); and the remote cells, not on Γ_{θ−1} (pieces of
companions, of either parity). For K to satisfy Occ.4 at r, every exchanged cell and every even
remote cell must be grazed once, through its non-K arc lying on Γ_m at some lap m ≡ θ (mod 2)
before r, while the passed cells and the odd remote cells must be left alone, which O3 guarantees
until end(K); an exchanged cell whose two new arcs both lie on K dooms K. After the formation lap
the non-K arc of an exchanged cell carries natParity θ and lies on Γ_θ or on another component
passing a cell exchanged by lap θ − 1. Both labels are possible a priori (λ_r(K) = natParity θ);
no label is assigned. Occurrence on this route: OPEN, for both labels.

### 3.4 Labels, the three moving anchors and the corners at an odd return

**O5** (PAPER DEDUCTION, A.4). At every odd lap m every half-edge of Γ_m carries 1 and every
half-edge of a cell outside V_m carries 0, so V_{m+1} = V_m: odd laps make no first visit.

**O6** (REFORMULATION, an equivalence, with PAPER DEDUCTIONS; A.5). Let r be odd and K a
component of tiling σ_r with Occ.2 and every cell odd. The non-K arcs carry λ_r(K) + 1 at stage
r; Γ_r carries 1 at r; Γ_{r+1} carries 0 and every companion attached by lap r + 1 carries 1, at
stage r + 1, on all their half-edges (`AttachedAt` (Companions.lean:30), `CompanionCell`
(Companions.lean:41)). Then:

- if λ_r(K) = 0: Occ.1 holds if and only if no non-K arc lies on Γ_r and none lies, in tiling
  σ_{r+1}, on a companion attached by lap r + 1; the Γ_{r+1} and visited clauses follow; Occ.5
  follows, and every neighbour of every cell of K is visited;
- if λ_r(K) = 1: Occ.1 holds if and only if no non-K arc lies on Γ_{r+1}; the Γ_r, companion and
  visited clauses follow; Occ.5 has content: a cell of K is a corner exactly when both neighbours
  across the sides of its non-K arc are unvisited, and such a corner would carry a left rotor and
  the symbol 1 (`blank_corner_parity_of_rotor` (BlankReturnCorners.lean:142),
  `blank_corner_symbol` (BlankReturnCorners.lean:115)), which Occ.4 does not forbid.

So exactly one moving origin curve carries content (Γ_r for label 0, Γ_{r+1} for label 1), and
exactly one of the companion clause (label 0) and the corner clause (label 1); the dependence of
the corner argument on the label is explicit. In the words of the record, line 145: "A visited,
all-odd component off the current origin curve is not automatically StageAnchorFree." O6 says
which clause remains: the companion clause for label 0, the next origin curve for label 1.

**O7** (PAPER DEDUCTION, A.6). For every return r and every half-edge p with Occ.1 and Occ.2, K
carries the reviewed `ComponentCertificate` (RequestLocalisation.lean:73) at r: through
`gammaCells_succ_subset` (DecisionDomains.lean:90) its cells avoid Γ_{r+2} as well, so K is
untouched by laps r, r + 1, r + 2 and is the component of p at r + 1, r + 2, r + 3. For a target
component end(K) ≥ r + 3, and end(K) ≥ r + 4 when its label is 0 (O3 fixes the parity of end(K)).

### 3.5 Constructions, and where they stop

**O8** (PAPER DEDUCTION, A.7). Let K be in its terminal phase from stage t, with end(K) counted
from t (O3 with m = t), and let p be a half-edge of K. For every odd r with t ≤ r < end(K) (the
persistence interval, at every stage of which K is the component of p), Occ(r, p) holds if and only
if r + 1 < end(K), K avoids the line and lies above it, and the clause of its label holds: for
label 0, no non-K arc lies, in tiling σ_{r+1}, on a companion attached by lap r + 1; for label 1,
no cell of K is a corner cell of V_r. For label 1 that clause is monotone in r (V_r only grows), so
the label-1 occurrence indices, the odd r of the persistence interval at which Occ(r, p) holds,
form an interval (of odd indices) within it. Nothing is claimed for r ≥ end(K), or about any later
re-formation of the same half-edges as a component.
Transfer from even returns (proved): if K satisfies Occ.1–Occ.5 at an even return m and its
label is 1, then Occ(m + 1, p) holds: persistence, all-oddness, corner avoidance and all four
clauses of StageAnchorFree at m + 1 are derived (O7 at m, O6 at m + 1). For label 0 exactly one
clause is not supplied: no non-K arc on a companion attached by lap m + 2. The record, line 146:
"Do not move an even-return configuration to an odd return without proving persistence,
all-oddness, corner avoidance and the full anchor condition there." For label 1 all of these are
proved; for label 0 the companion clause is the exact missing piece. That such a configuration
exists at an even return: EXISTENCE NOT PROVED.

**O9** (CONDITIONAL; A.8). If K is a component of tiling σ_θ not containing the axis edge, no
cell carries both of its arcs, some cell of K is even at θ, and every cell of K even at θ has its
non-K arc on Γ_θ, then lap θ grazes exactly those cells and K is in its terminal phase from θ + 1
(one-step completion).
Proposition VI of the residual report (lines 202–208) is the case of a component formed by lap
θ − 1 whose only even cell is doubly passed. No actual-history result supplies these hypotheses
at any stage (EXISTENCE NOT PROVED).
For K to satisfy the target at an odd r with θ + 1 ≤ r < end(K), O8 requires the line and
half-plane conditions and the clause of its label natParity θ, and O7 gives end(K) ≥ θ + 5: at
such an r, the three moving anchors reduce to r + 1 < end(K), one origin curve being automatic by
parity, plus the companion clause for label 0; none of this is established. Nothing is claimed for
r ≥ end(K).

### 3.6 What is proved, and for which class

For every target component at every odd return, both labels and both routes: O1–O8 hold (they
are restrictions of the actual history, not occurrences). Subclass exclusions: components with a
re-forming last contact; components with a cell carrying both of their arcs; components with
end(K) ≤ r + 2, or ≤ r + 3 when the label is 0. Not proved: existence (A) — no actual-history
result produces an all-odd component off the origin curve at any stage; exclusion (B) — nothing
forces, for every all-odd component at an odd return, a touch by its one moving origin curve, a
companion contact (label 0) or a corner (label 1).

## §4 Guards, and the first unsupported implication

Guards met. Formation stages and contact parities come from the actual history (Theorem II, O3),
never from permitted data. Persistence through an exchange is not assumed: O3 proves that an
exchange ends a component. The grazes before eligibility are consequences of all-oddness at r
(O4), not assumptions, and no finite-waiting argument is used. Occurrence is not inferred from a
missing obstruction, nor impossibility from the conditional O9. Corners are those of the actual
V_r, none deleted. No residual answers, transducer correctness or coefficient pattern replaces
an actual-history condition: Z_r for δ_K is derived from Occ.4. The comparison (U) of the
frontier report (lines 94–100) is neither used nor presented as a smaller missing lemma.

The first unsupported implication. Let (OC) be: there are a stage k and a cell w with π_k(w) = 1
that is not a cell of Γ_k (an odd cell off the current origin curve). Let (DG) be: there are a
lap m and a cell w that lap m passes once with π_m(w) = 0 and whose arc on Γ_m is not on Γ_{m+1}
(a detaching graze). **O10** (PAPER DEDUCTION, A.9): (OC) ⟺ (DG); and Occ(r, p) implies that some
stage has a component not containing the axis edge all of whose cells are odd and off the current
origin curve (at r itself), which in turn implies (OC). Quantifiers: existential, over the stages
and cells of the single actual history; dependencies: the stage certificate (labels, cell
equation, zero labels at unvisited cells) and `Certificate.h1` (Realisation.lean:213).
Relation: (OC) is WEAKER than the target (implied by it, not shown to imply it, since it drops
the component, the odd index, the anchors, the line, the half-plane and the corners); it is not a
renaming. Status: OPEN, decided by no source read. A proof of ¬(OC) would exclude the target
outright (B); a proof that the target occurs would prove (OC) with it.
Unsuccessful approaches, including a corrected claim of the first pass, are listed in A.10.

## §5 Verdict

- **C** (limited): new actual-history restrictions valid for every target component at every odd
  return and for both labels (O1, O3–O8), subclass exclusions (re-forming last contacts, cells
  carrying both arcs, short ends), a proved construction step (O8: from a label-1 instance at an
  even return to the target one return later) and a conditional one (O9). The remaining bridge:
  an actual-history statement that produces a component in its terminal phase from some stage t,
  avoiding the line and above it, and an odd return r with t ≤ r and r + 1 < end(K) at which the
  clause of its label holds (O8); its first rung is (OC), weaker than the target.
- **D** (occurrence): neither existence (A) nor exclusion (B) is obtained; the failed routes are
  those of §3.2–§3.5 and A.10, none promoted to an impossibility.

A and B do not hold, so the questions attached to them do not arise; for the record, an
occurrence would defeat zero forcing from the three families at that return only, and
determination would stay open (a nonzero survivor is a certified alternative, not a second
return); an exclusion of this family would leave changes supported on several components, and
determination, untouched. Recommendation (one task): decide (OC), equivalently (DG). No Lean
formalisation is recommended: the new results are short assemblies of kernel-checked facts and
earlier paper results and change no open status; if one theorem were to be secured, it would be
O3 as stated in §3.1 (uncompiled). Nothing is started.

## Hypothesis table

Legend: + used, · not used; (b): c only through the stage certificate of the blank start, s
σ_0 = blank used directly, k the blank-start corner theorems; (a): A all four clauses, – none;
PD paper deduction, K-C kernel-checked, EPR earlier paper result, ENP EXISTENCE NOT PROVED.

| Result | Hypotheses | Quantifies over | o | b | ρ | f | a | Status |
|---|---|---|---|---|---|---|---|---|
| O1 | all cells of K odd at m | every m, K; SH | · | c | · | · | – | PD on K-C |
| O2 (§2) | Occ(r, p) | every target; SH (δ_K: CA) | · | c | + | + | A | K-C 2–3; PD 1, 4–6 |
| O3 | Y not containing the axis edge | every m, Y, k ∈ [m, end(Y)]; SH | · | c | · | · | – | PD |
| O4 | K at r, no axis edge | every r, K; SH | · | c, s | · | · | – | PD on EPR (Theorem II) |
| O5 | m odd | every odd lap m; SH | + | c | · | · | – | PD on K-C |
| O6 | r odd; Occ.2; all cells odd | odd r, K; SH | + | c, k | · | · | A | REFORMULATION |
| O7 | Occ.1, Occ.2 at r | every r, p; SH | + (bound) | c | · | · | A | PD on K-C |
| O8 | terminal from t, odd r in [t, end(K)); or m even | such K; SH | + | c, k | · | · | A | PD |
| O9 | stated hypothesis on K at θ | that class; SH | · | c | · | · | – | CONDITIONAL, ENP |
| O10 | none | the single history; SH | · | c | · | · | – | PD; (OC) OPEN |
| §3.2 (θ = 0) | r odd, θ(K) = 0 | every odd r; SH | + | s | · | · | A | PD on EPR (Theorem V) |

## Appendix A — Proofs

**A.1 (O1).** If V_m w = false, the field unvisited_zero of the stage certificate
(`stageCertificate` (Returns.lean:174), a `Certificate` with origin natParity m by
`stageCertificate_origin` (History.lean:154), labels equal to λ_m by `stageCertificate_eq_history`
(History.lean:109)) gives λ_m = 0 on all four sides of w, and the cell equation gives π_m(w) = 0.
If both arcs of w lay on K, `Certificate.cell_equation_arcs` on two sides of different arcs and
constancy on K would give π_m(w) = λ_m(K) + λ_m(K) = 0. So w is visited, exactly one of its arcs
lies on K, and the cell equation leaves λ_m(K) + 1 on the other. Only the certificate is used.

**A.2 (O3).** Induction on k from m, with Y the component of its half-edges at k. A half-edge of
Y on Γ_k would put Y and Γ_k in one class of the equivalence `curve_equivalence`
(TilingConnectivity.lean:18), so the axis edge would lie in Y: a cell of Y lies on Γ_k only
through its non-Y arc, a cell carrying both arcs of Y never does, and a touched cell is passed
once (`visitCount_one_iff` (Lap.lean:221)). Γ_k carries natParity k (`Certificate.gamma_label`
(Propagation.lean:37)), and the cell equation at stage k gives the non-Y arc of w the label
λ_m(Y) + π_k(w); so w is touched only if natParity k = λ_m(Y) + π_k(w). If natParity k = λ_m(Y),
the touched cells are even and, passed once, are not exchanged (`exchanged_single_iff`
(Lap.lean:167)); no cell of Y is exchanged, so its tiles are unchanged (`tiling_lap_of_not`
(Lap.lean:143)), Y is the component at k + 1 (`connected_iff_of_agree`
(ContactPersistence.lean:47)), its labels are unchanged (`stageCertificate_succ_τ`
(ContactParity.lean:126), `lapLabels` (Lap.lean:102): no half-edge of Y is on Γ_k), and each
touched cell gains 1 (`lapSymbols` (Lap.lean:84)). If natParity k = λ_m(Y) + 1, the touched cells
are odd and exchanged; such a touch is therefore the end. At k = end(Y) let w be exchanged; its
new tile is the switch (`tiling_lap_of` (Lap.lean:147)); for a side s of Y's arc at w the new
partner of s is neither s (`Tile.mate_ne` (TruchetTiles.lean:22)) nor its old partner
(`Tile.switch_partner_distinct` (TruchetTiles.lean:30)), so it is a side u of the non-Y arc and
⟨w, u⟩ lies on Γ_k, not on Y; were Y the component at end(Y) + 1, it would contain ⟨w, s⟩ and,
one tile-arc step away, ⟨w, u⟩. The consequences follow because before end(Y) a cell changes
parity only at a graze, from even to odd.

**A.3 (O4).** K persists on [θ, r] (definition of θ, residual report §1), so no lap of [θ, r)
exchanges a cell of K and A.2 applies from m = θ; λ_θ(K) = natParity θ by Theorem II(3), and
λ_0 = 0 for θ = 0. Before end(K) a cell changes parity only at its one graze; a cell carrying
both arcs of K is never touched and is even; cells unvisited at θ were never passed and carry
the symbol 0. This gives the equivalence. Contacts of K in [θ, r) are therefore grazes at laps of
the parity of θ. If θ ≥ 1, lap θ − 1 exchanged a cell of K (Theorem II(2)), even after that lap
(an exchanging single pass starts odd; a double pass starts even, `Certificate.h1`, and adds 2),
so it is grazed in [θ, r); if θ = 0 every cell is. Hence the last contact
(`lastContact_of_visited` (ContactIndex.lean:147)) is a graze with j ≥ θ and the parity of θ;
K is all-odd from j + 1 (no touch in (j, r)) and not at j. The three kinds of §3.3 exhaust the
cells of K: a cell passed by lap θ − 1 is exchanged or is passed once without exchange (a double
pass exchanges: Fact 4 of the residual report), and at a remote cell the half-edges of K lie on
companions attached by that lap (Lemma 3 of the residual report). At a passed cell the old
Γ_{θ−1} arc gets natParity θ while the other arc keeps
natParity(θ − 1) by the flip law (`Certificate.flip_law_fst` (Propagation.lean:50),
`Certificate.flip_law_snd` (Propagation.lean:59)), so K holds the old Γ arc; an exchanged cell
carries natParity θ on all four sides after its lap (the flip law and the label update).

**A.4 (O5).** At odd m, `Certificate.gamma_label` for the stage certificate (origin natParity m)
puts 1 on every half-edge of Γ_m, while its field unvisited_zero puts 0 on every half-edge of a
cell outside V_m; so no such cell is a cell of Γ_m, and V_{m+1} = V_m by `visitedIter_succ'`
(Returns.lean:117). Symbolic in m: no lap is selected.

**A.5 (O6).** Labels: Γ_r carries natParity r = 1 and Γ_{r+1} carries 0. A companion attached by
lap r + 1 is the component, in tiling σ_{r+1}, of the off-Γ_{r+1} arc of a site c passed once and
exchanged (`AttachedAt`, `OnCompanion` (Companions.lean:34)); the flip law at c, for the stage
certificate of r + 1, gives that arc natParity(r + 2) = 1 (`Certificate.label_arcEntry`
(Certificate.lean:71) moves the label to the off-Γ entry side), hence to all of its component. A
K-arc lies neither on Γ_r nor, once K persists to r + 1, on Γ_{r+1}, since the axis edge — the
half-edge ⟨(0, 0), south⟩, the case u = 0 of §2, item 5 — lies on the line and Occ.2 keeps it off
K (A.2). Non-K arcs carry λ_r(K) + 1 at r (A.1) and keep it at
r + 1 where lap r does not touch K. Label 0: non-K arcs (1) may lie on Γ_r (1), a genuine clause;
if none does, K persists to r + 1 and Γ_{r+1} (0) passes no non-K arc (1); companions (1) carry
no K-arc (0) but may carry non-K arcs: genuine. Label 1: non-K arcs (0) are not on Γ_r (1), so K
persists to r + 1; non-K arcs may lie on Γ_{r+1} (0): genuine; companions (1) carry no non-K arc,
and a K-arc on a companion would make K that companion, whose site — a cell of K passed once by
Γ_{r+1} — has its non-K arc on Γ_{r+1}, which the genuine clause excludes. Visitedness: A.1.
Corners: if a corner c of V_r, with absent neighbours on adjacent sides s and t, is a cell of K,
then ⟨c, s⟩ and ⟨c, t⟩ are not on K (their `cross` (Lattice.lean:22) images lie in unvisited
cells, and every cell of K is visited); the tile at c pairs s with t or with the side opposite t
(`Tile.mate_ne`, `Tile.noncrossing_partner` (TruchetTiles.lean:31), and the closed table of the
sides adjacent to s); in the second case both arcs contain s or t and c is not a cell of K; in
the first, K holds the inward arc and π_r(c) = λ_r(K), because the outward arc carries 0
(cross-consistency and the unvisited zeros). With Occ.4 this forces label 1. Neighbour forms: the
neighbours across the two sides of a cell's K-arc are cells of K; for label 0 the non-K arc
carries 1 while a side whose neighbour is unvisited carries 0, so all four neighbours are visited;
for label 1, of the four adjacent pairs of sides only the pair of the non-K arc contains no
K-side, so the cell is a corner exactly when both of its neighbours are unvisited (a closed table).
The label-parity relation at corners is in the residual report (Appendix 4, lines 480–496; §5,
lines 288–292); its label-0 case generalises the primordial (Cor) argument of Theorem V.

**A.6 (O7).** Occ.1 puts the cells of K off Γ_r, Γ_{r+1} and the companions of lap r + 1
(lapSymbols σ_r is σ_{r+1}, `lapIter_succ'` (Returns.lean:112)); `gammaCells_succ_subset` at
j = r + 1 then puts them off Γ_{r+2}. With `not_gammaCell_iff` (Companions.lean:46) and
`lapIter_add` (DecisionDomains.lean:32) they are untouched during the three laps
(`UntouchedDuring` (Transport.lean:109)), so their tiles are unchanged and K is the component of p
at r + 1, r + 2, r + 3 (`connected_iff_of_agree`); the cells are off
`K2` (DecisionDomains.lean:68) (its parts are Γ_r, Γ_{r+1} and part of the companions of lap
r + 1); p is off Γ_{r+k} for k ≤ 2 (an untouched cell) and for k = 3 (the axis edge is not in K);
and K avoids the line at r + k, being the same set of half-edges. These are the seven fields of
`ComponentCertificate`. For a target, no exchange occurs at laps r, r + 1, r + 2,
so end(K) ≥ r + 3; by A.2 end(K) has the parity λ_r(K) + 1, and r + 3 is even, so end(K) ≥ r + 4
when the label is 0 (r is odd).

**A.7 (O8).** By A.2 with m = t, no lap of [t, end(K)) touches K and lap end(K) does, so K is
the component of p, with its odd symbols unchanged, at every stage from t to end(K). Let r be odd
with t ≤ r < end(K). Lap r does not touch K, and lap r + 1 touches it exactly when r + 1 = end(K);
so the clauses on Γ_r and Γ_{r+1} hold exactly when r + 1 < end(K). A.5 supplies the rest, Occ.2
and Occ.3 being properties of the same set of half-edges throughout. Nothing beyond stage end(K)
is used. Monotonicity for label 1: V_m ⊆ V_{m′} for m ≤ m′ (`visitedIter_succ'`), and a cell of
V_m that is not a corner of V_m is not one of V_{m′} (its absent neighbours at m′ were absent at
m). As r + 1 < end(K) persists to every smaller r, and the corner clause to every larger one, the
label-1 occurrence indices form an interval within t ≤ r < end(K).
Transfer: at an even m with Occ.1–Occ.5 and label 1,
A.6 at m makes K untouched by laps m, m + 1, m + 2; at m + 1 its cells are visited and off Γ_{m+1}
and Γ_{m+2}; the companions of lap m + 2 carry natParity(m + 3) = 1 at stage m + 2 (the flip-law
step of A.5), the non-K arcs carry 0, and a K-arc on a companion would give a site on Γ_{m+2}
among K's cells; Occ.2 and Occ.3 (same half-edges), Occ.4 (unchanged symbols) and Occ.5 (monotone)
hold at m + 1. For label 0 the non-K arcs carry 1, like the companions of lap m + 2, and nothing
places them off those companions.

**A.8 (O9).** Γ_θ carries natParity θ, which is the label of K because, by hypothesis, K has an
even cell whose non-K arc lies on Γ_θ (the cell equation at that cell); by A.2 lap θ grazes
exactly the even cells whose non-K arc lies on Γ_θ — all of them, by hypothesis — and touches
nothing else; K persists and every cell is odd at θ + 1. Without an even cell the hypotheses do
not exclude that lap θ is end(K), and nothing is claimed.
Proposition VI: one doubly passed exchanged cell x₀, all other cells passed once without
exchange, no companion piece; its proof (the residual report, lines 468–476) was re-checked.

**A.9 (O10).** (DG) ⟹ (OC) at k = m + 1: w is odd after an unexchanged single pass of an even
symbol; its arc on Γ_m is off Γ_{m+1} by hypothesis; its other arc carried natParity m at stage m
(cell equation with π_m(w) = 0 and Γ_m carrying natParity m) and keeps it, while Γ_{m+1} carries
natParity(m + 1); so w is not a cell of Γ_{m+1}. (OC) ⟹ (DG): an odd w is visited (A.1), so some
last lap m < k passes it; that pass was single, unexchanged and from an even symbol (a double
pass starts even and keeps the parity, an exchanging single pass ends even); if its arc on Γ_m
were on Γ_{m+1}, either m + 1 < k and lap m + 1 would pass w, or m + 1 = k and w would be a cell
of Γ_k. Ladder: at r the cells of a target component are odd and off Γ_r (Occ.1).
Under ¬(OC): the old arc of an unexchanged single pass at lap m carries natParity(m + 1), the label
of Γ_{m+1}, and the other arc natParity m; `Certificate.h1` forbids a double pass of the now odd
cell; so lap m + 1 passes it once through the same arc and exchanges it. Let c be a corner of V_k
at an even return k, first visited at lap m, an even lap ≤ k − 2 (O5). For m + 1 ≤ j ≤ k, c is a
corner of V_j (V only grows), so `blank_corner_symbol` (BlankReturnCorners.lean:115) gives it the
symbol 1 or 2 at stage j. The first visit was a single pass: a double pass would put all four
half-edges of c, and with them their `cross` (Lattice.lean:22) images, on Γ_m, so all four
neighbours of c would lie in V_{m+1} ⊆ V_k, whereas two of them do not. That pass takes c from the
symbol 0 (never passed before; σ_0 = blank) to 1; under ¬(OC), lap m + 1 passes c again and leaves
the symbol 2; the first further pass before k would leave the symbol 3 or 0 at the stage after it,
which the corner theorem excludes. So under ¬(OC) every corner at an even return carries 2 and was
visited at two consecutive laps, m and m + 1, and at no other lap before k. Nothing more was
obtained.

**A.10 Unsuccessful approaches.** (1) Deriving (OC) by contradiction: under ¬(OC) every unexchanged
single pass at a lap m is followed at lap m + 1 by an exchanging single pass through the same arc,
and at every even return k every corner of V_k carries the symbol 2, visited at two consecutive
laps (A.9); no contradiction with the corner tables or `extremal_cell_visits`
(NonRepetition.lean:191), which allows a corner departed once or twice, was found. (2) Proving
(OC) through a symbol-1 corner at an even return (which would give it, O5): no result supplies
one; `extremal_single_visit` (NonRepetition.lean:252) needs equal rotor fields at both ends of
the interval. (3) A contradiction from the labels alone: none; both labels are consistent with
every clause (O6). (4) A candidate through corner cells: the component of a corner's inward arc
passes that corner and so violates Occ.5. (5) A planar potential for λ: a reformulation only,
not used. (6) The first-pass claim that the label-1 transfer from an even return lacks the
Γ_{m+2} clause: wrong, since that clause follows from Occ.1 at m (O7); corrected in O8.

## Appendix B — Citation details, reading and discrepancies

Every Lean citation of this report is exact at the baseline, name and line: the subagent's list of
88 entries passed the citation checker. The earlier reports and the record are cited by path and
line, the residual report by the lines of the file as it stands after the append (its first 620
lines unchanged). Reading behind the citations (the subagent's): in full — ContactIndex,
ContactPersistence, ContactParity, ComponentToggle, SymmetricPair, ReflectionReturns, CornerCells,
CornerVisits, BlankReturnCorners, CornerAvoidance, Certificate, Propagation, Companions, Lap,
Transport, Returns, History, ChangeLabelBalance, VisitFluxRuns, TilingConnectivity, the residual,
simultaneous and frontier reports, the brief, the commission and AGENTS.md; in part — the record
(lines 1–12, 70–169), ChangeParityCount (1–100), DecisionDomains (1–100, 255–279), AdmissibleChange
(56–115), RequestLocalisation (1–100), NonRepetition (186–278); declaration or statement lines only,
through searches — MirrorCompression, ReflectionLap, Reflection, AxisEdges, AxisIncidence,
Realisation, Symbols, Lattice, TruchetTiles, ExtremalCell, ReturnDataInjectivity. Discrepancies in
the earlier reports read: none found.

## Provenance

GMT (UTC), 2026-11-15; three items, separately attributed.

(1) The orchestrating session's: the commission (pasted 18:37:09) is recorded verbatim, with the
session's clock readings, in docs/m6_all_odd_residual_occurrence_instruction_verbatim.md (210 lines,
the last 204 the commission; sha256
e0a093c53d3772395b9e2b6a1a73316b0c156ead2f2cc317e168e223ef593c4d), placed 18:42:45 on the branch
created at 18:41:55, before any report or Lean source was opened for this milestone. It then read
the residual report in full, parts of ComponentToggle, Companions, CornerCells, AxisIncidence,
SymmetricPair, Certificate, Propagation, VisitFluxRuns, ChangeParityCount and NonRepetition, and its
own notes on earlier milestones, and wrote a sealed note and the brief, paper only; the subagent
opened the note after its own first pass. The clarification was appended to the residual report at
20:06:24 and, after the subagent's first stop, replaced at 20:11:20; that section's own provenance
paragraph records the stop and the replacement. The session ran no compiler, verifier, solver or
enumeration. Its disclosure: once, in its reasoning only, after the record was placed and before any
source was opened (logged 18:47:14), it asked itself what the first exchange of the blank history is
and, in answering, stepped the first two laps (lap 0 passing the cells of the origin curve of the
blank tiling without exchange, lap 1 exchanging them), and stopped. That is hand-tracing, which the
commission excludes, mental hand-tracing included; it is the third such lapse of this session in two
milestones. Nothing was written from it, and no statement of the note, the brief or this report
rests on it.

(2) The subagent's: UTC, 2026-11-15, from its clock; reading as listed in Appendix B. First pass
hashed and made read-only 20:44:32 (sha256 86f5f380…10d9); the sealed note first listed 20:44:41.
Adopted after re-derivation: (OC) ⟺ (DG) with its ladder, O5 and the neighbour forms in O6;
corrected: the note's sentence that no subclass is excluded. Ran: the citation checker (19:19,
20:52), the quotation-table check (19:20, 20:52) and the preservation lists (19:08, 19:23,
20:57–20:58). No compiler, verifier, solver or enumeration was run, and no lap, return or cell was
traced or evaluated, by this agent as far as its clock records. Disclosed: two Write calls in one
message (19:18) and one top-level change of directory inside a command (20:58). Mathematical
failures: A.10. Tooling failures and refusals of Phases A1 and A2: none recorded. Conduct (one Bash
call per message, the leading `cd`, `git -C`, `python3 -I`, the reading rules) is audited by the
orchestrating session from the transcript; this report makes no self-assessment of it.

(3) The orchestrating session's: the subagent returned the clarification (19:27:01) and this report
(21:17:10) as text and wrote nothing in the repository; the session received the report's hand-back
at about 22:36 and placed a first form of this file at 22:47:00. Checked before that placement, by
its own commands: the repository state and the three hash lists (of the 4,912 previously tracked
files, 4,911 unchanged and the residual report changed by the append alone, its first 51,347 bytes
being the committed file; 4,339 archive files and 1,514 untracked files unchanged); the subagent's
137 submitted tool calls, by script, in two passes (no compiler, verifier, solver or enumeration; no
refused or failed call; its first pass hashed and made read-only at 20:44:32, before the sealed note
was first named at 20:44:41); the reading list of Appendix B against the line ranges of its Read
calls (they agree); every Lean citation, name and line, and the four quotations, with the two
checkers; the statements of all cited declarations, the fields of ComponentCertificate and the
definitions of DecisionDomains used, read against each use. It re-derived O1 and O3–O10, the six
items of §2 and the proofs A.1–A.9 on paper and found no error; two gaps escaped it. The author's
review of the placed, uncommitted file (pasted 22:54:32) required one correction: O8 extended beyond
the interval its proof controls, nothing proved excluding that the same set of half-edges forms a
component again after end(K); the gap was in the returned sentence and in the session's first
replacement of it. Held before staging, the subagent returned (23:21:27) corrected text for O8, A.7
and the O8 row of the table and, from its own check of every use of end(K) and of the session's
changes, for the last sentence of O3 and its row, two phrasings (§3 and O4), the last sentences of
O9, the remaining bridge of §5 and the corner step of A.9, where neither party's wording had
excluded a double first pass of a corner. The session checked each against the author's note and the
sources, adopted them in the subagent's wording, and composed the present file at 23:26:11, the
replacement being its next command. Read, not re-derived here: the results of earlier reports cited
as such (Theorem II, Lemma 3 and Theorem V of the residual report, which the session re-derived in
the previous milestone; Proposition 6.2 and A.7 of the simultaneous report). Two departures from the
brief found in the transcript, both disclosed in item (2): the message with two Write calls
(19:18:47 and 19:18:50) and the command that changed directory into the notes directory (20:58:33);
neither touched the repository. Changed by the session in the returned text, in wording and
hypotheses, no result added or removed: §1, 'implies none of the other clauses' reworded; §3.2,
'when finite' added to end(K); §3.3 and A.3, the three kinds of cells named in words instead of the
letters E, P and U (the frontier report's comparison is (U)), with the reason why they exhaust the
cells of K; O9 and A.8, the hypothesis that some cell of K is even at θ, without which lap θ may be
end(K); §4, the last sentence on (OC) reworded as an implication; A.5, the axis edge identified;
here the opening line and items (1) and (3). Changed after the author's review, in the subagent's
wording: O8, restricted to odd r with t ≤ r < end(K), with A.7 and its row, no claim being made
about r ≥ end(K) or a later re-formation; the last sentence of O3 and its row; the two phrasings;
the last sentences of O9; the bridge of §5; the corner step of A.9; the closing sentence of A.8.
Kept as returned: the two-line title (the title line prescribed by the brief exceeded the brief's
own width limit) and the length of the main text, about 4,000 words against the brief's figure of
2,000 to 3,000.

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the
orchestrating Claude Fable 5.2 session.
