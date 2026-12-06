# M2: the equality case v = u + ρ + 2 (a paper corollary) and two replacement passages — paper_v1

Blind first version by the Phase 1b subagent, written from the sources (log:
/private/tmp/claude-501/s/287161708042/scratchpad/lrs/steps_log.txt). No Lean, Lake, verifier, exporter or nanoda was
run for it, and nothing was evaluated.

Status, per step: KC, kernel-checked by the pinned Lean in this milestone (only the two theorems of
TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean); KT, an existing Lean declaration whose statement
was read (its proof is not re-checked here; private where said); EP, an earlier report's paper deduction (document
and line), never called proved; NP, a new paper deduction made here, never called proved; OPEN. Quotations:
«text»[M2:path:n] is verbatim from line n of that repository file (n–m: the lines joined by single spaces) in this
milestone's tree, 487ffcd1 plus the new module (from 7a95453d to 487ffcd1 only the parent and its record were added,
so the parent's tags point to the same lines); «text»[C:n] is verbatim from line n of
docs/m2_lower_row_separation_equality_case_instruction_verbatim.md, the commission's record. Parent:
docs/m2_top_right_first_contact_shared_base_curve_audit.md. Note: docs/m2_rho_ge_four_audit_corrections_note.md.
Notation: σ_k = lapIter k Parity.blank, T_k = tiling σ_k, Γ_k its origin curve,
«def OnGamma (σ : SymbolField) (p : LatticeHalfEdge) : Prop := (tiling σ).CurveConnected axisEdge p»[M2:TurmiteLean/Parity/Lap.lean:27],
vc_k = visitCount σ_k, M = returnMask u v; t, F and δ = labelDifference u v as in the commission; a first-contact
cell is a cell y with SinglePass u v ρ y; a support half-edge is a half-edge q with δ q = 1.

## Part A — the shared-curve corollary (the commission's §2)

### A.1 Hypotheses and statement

(H=): «Fix an admissible pair as above, set r = u + ρ and assume v = r + 2.»[C:35] "As above" is the commission's
§1: u % 2 = 1, v % 2 = 1, u < v, BlankReturnDataEq u v and FirstSinglePass u v ρ.

c★ is the cell that topRight_cell_ne_first_contact (KT) chooses for this pair before any y: TopRight F c★, one
departure in [t u, t v), and c★ ≠ y for every first-contact y; the module's topRight_cell_not_connected_lower_support
(KC) takes its top-right conjunction in the contract. TopRight F determines the cell (NP: two such cells have equal
rows by the row maxima, then equal columns; the parent's EP source calls this a «short paper argument»[M2:docs/m2_top_right_cell_first_contact_report.md:252]),
so c★ is also the note's cell: «Let c★ be the top-right cell of the footprint of [t_u, t_v)»[M2:docs/m2_rho_ge_four_audit_corrections_note.md:15].

q★ = ⟨c★, Side.south⟩. C★, the component of q★ in T_u, is the set of half-edges p with
(tiling σ_u).CurveConnected q★ p, the class of q★ for «Equivalence T.CurveConnected»[M2:TurmiteLean/TilingConnectivity.lean:18],
i.e. (tiling σ_u).curveComponent q★ (line 20). A cell x is incident to C★ if ⟨x, s⟩ ∈ C★ for some side s.

Conclusion, as displayed: «∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ δ ⟨y,b⟩ = 1 ∧ Tᵤ.CurveConnected q★ ⟨y,b⟩.»[C:37-38]
Status: NP, conditional on (H=) and on the EP premise P★ (step 0). No pair satisfying (H=) is exhibited or excluded.

### A.2 Declarations and steps

Declarations (statements read in this phase; path and first line; the hypotheses each statement has):
- topRight_cell_ne_first_contact, TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:262 (KT; its proof uses
  private lemmas): u % 2 = 1, v % 2 = 1, u < v, BlankReturnDataEq u v, FirstSinglePass u v ρ.
- topRight_cell_not_connected_lower_support, TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:121
  (KC): u % 2 = 1, v % 2 = 1, u < v, BlankReturnDataEq u v, the top-right conjunction for c, y.2 ≤ -1,
  labelDifference u v ⟨y, b⟩ = 1; every side s.
- labelDifference (Shadow.lean:51) and returnMask (line 55), definitions; labelDifference_admissible
  (TurmiteLean/Highways/PlateauSeparation/Shadow.lean:59): i % 2 = 1, j % 2 = 1, BlankReturnDataEq i j.
- AdmissibleChange.constant_on_connected (TurmiteLean/Parity/AdmissibleChange.lean:146): an admissible δ and
  «(h : (tiling σ).CurveConnected p q) : δ p = δ q»[M2:TurmiteLean/Parity/AdmissibleChange.lean:147]; the field
  «arc_constant : ∀ p, δ ((tiling σ).internal p) = δ p»[M2:TurmiteLean/Parity/AdmissibleChange.lean:67]; changeMask
  (line 78), a definition.
- historyParity_blank_const_off_gamma (TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:69): only
  ∀ m < n, ¬ OnGamma σ_{i+m} p; no collision hypothesis. labelDifference_zero_on_gamma (Bounds.lean:93) and
  gap_bound_parity (Bounds.lean:143): i % 2 = 1, j % 2 = 1, BlankReturnDataEq i j, FirstSinglePass i j τ (the
  latter also i < j). parity_one_ne_zero (Bounds.lean:62) and parity_double
  (TurmiteLean/Parity/Propagation.lean:30): none.
- SinglePass (TurmiteLean/Highways/PlateauFirstContact/Contact.lean:52), a definition; firstSinglePass_three_le
  (Contact.lean:168): i % 2 = 1, j % 2 = 1, BlankReturnDataEq i j, FirstSinglePass i j τ. zero_below and
  mask_positive_iff_singlePass (TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:97, 151): the same four.
- AttachedAt (TurmiteLean/Parity/Companions.lean:30), OnCompanion (line 34), GammaCell (line 38), definitions;
  gammaCell_iff (line 43): none; onGamma_lap_confined (line 93): only
  «(h : OnGamma (lapSymbols σ) p) :»[M2:TurmiteLean/Parity/Companions.lean:93].
- onGamma_mate (TurmiteLean/Parity/Lap.lean:49): none; tiling_lap_of_not (line 143): ¬ Exchanged σ x;
  not_exchanged_of_zero (line 176): visitCount σ x = 0. lapIter_succ' (TurmiteLean/Parity/Returns.lean:112): none.
- connected_iff_of_agree (TurmiteLean/Parity/ContactPersistence.lean:47): only
  «(h : ∀ q, T.CurveConnected p q → T' q.cell = T q.cell) (q : LatticeHalfEdge) :»[M2:TurmiteLean/Parity/ContactPersistence.lean:48].
  curve_equivalence (TurmiteLean/TilingConnectivity.lean:18): none.
- arcEntry_mem (TurmiteLean/Parity/Symbols.lean:103): none; arcEntry_pair (line 119): u ≠ s and u ≠ t.mate s.

0. **P★: δ q★ = 1.** EP, the note's §1 (cited by the commission): c★ ∈ M, «2. **Mask** (EP: M6, C3, line 187; EP, audit, line 36).»[M2:docs/m2_rho_ge_four_audit_corrections_note.md:25];
   its support arc, «3. **Arc** (EP, audit, line 37).»[M2:docs/m2_rho_ge_four_audit_corrections_note.md:26], is
   the south–west arc of its tile in T_u = T_v; and «Fix q★ on that arc: δ q★ = 1.»[M2:docs/m2_rho_ge_four_audit_corrections_note.md:27]
   The south side lies on that arc. Not a Lean result: «Nothing here states anything about support arcs, base curves, base anchors, terminal pairs or reachability»[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:66].
   Not re-derived: the note works under the reachability audit's hypotheses («The audit's hypotheses are retained (record line 16).»[M2:docs/m2_rho_ge_four_audit_corrections_note.md:9]),
   which I did not open; its steps 2–3, as written, name no hypothesis on ρ, and under (H=) 4 ≤ ρ holds anyway (step 13).
1. **δ = 1 on C★.** KT: labelDifference_admissible and constant_on_connected make δ constant on T_u components
   (and along T_u arcs, arc_constant); with P★, every half-edge of C★ has δ = 1.
2. **A lap j with r < j < v and q★ on Γ_j.** NP (EP agreement: parent line 59): the argument of the private proof
   FirstContact.lean:208–228, written there for a chosen ⟨y, s⟩, run for the fixed half-edge q★. If no m < v − u had
   OnGamma σ_{u+m} q★, historyParity_blank_const_off_gamma at n = v − u would give h_v q★ = h_u q★, so
   δ q★ = h_u q★ + h_u q★ = 0 by «theorem parity_double (a : Parity) : a + a = 0»[M2:TurmiteLean/Parity/Propagation.lean:30],
   against P★ (parity_one_ne_zero). An m ≤ ρ is excluded by labelDifference_zero_on_gamma,
   «∀ k, k ≤ τ → ∀ q : LatticeHalfEdge, OnGamma (lapIter (i + k) Parity.blank) q → labelDifference i j q = 0»[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:95].
   So j = u + m works. «This uses only existence and the open interval.»[C:41] Neither the number of laps of
   [u, v) with q★ on their origin curve nor the parent's uniqueness of j₀ is used.
3. **j = r + 1.** NP, arithmetic: r < j < v = r + 2.
4. **q★ is off Γ_r.** KT: labelDifference_zero_on_gamma at k = ρ would give δ q★ = 0, against P★.
5. **OnCompanion σ_r q★.** KT: «lapIter (k + 1) σ = lapSymbols (lapIter k σ)»[M2:TurmiteLean/Parity/Returns.lean:112]
   turns step 3 into OnGamma (lapSymbols σ_r) q★, and onGamma_lap_confined, applied in its stated direction, gives
   «OnGamma σ p ∨ OnCompanion σ p»[M2:TurmiteLean/Parity/Companions.lean:94] at σ = σ_r, p = q★; step 4 leaves the
   second disjunct. No converse of it is used.
6. **y and b.** KT, definitions: OnCompanion is «∃ x u, AttachedAt σ x u ∧ (tiling σ).CurveConnected ⟨x, u⟩ p»[M2:TurmiteLean/Parity/Companions.lean:35]
   and AttachedAt is «visitCount σ x = 1 ∧ Exchanged σ x ∧ ¬ OnGamma σ ⟨x, u⟩»[M2:TurmiteLean/Parity/Companions.lean:31].
   So there are a cell y and a side b with vc_r y = 1 (y is passed once by the lap r), Exchanged σ_r y,
   ¬ OnGamma σ_r ⟨y, b⟩, and T_r.CurveConnected ⟨y, b⟩ q★.
7. **Whole-component tile agreement through T_r: T_r x = T_u x for every cell x incident to C★.** NP from KT;
   EP agreement: claim A, «So C★ keeps its tiles through T_{u+ρ} (Lap.lean:143, 176)»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:57],
   used at parent line 67. Let ⟨x, s₁⟩ ∈ C★, k < ρ, and suppose vc_{u+k} x > 0. gammaCell_iff gives a side s with
   OnGamma σ_{u+k} ⟨x, s⟩, so δ ⟨x, s⟩ = 0 (labelDifference_zero_on_gamma); δ ⟨x, s₁⟩ = 1 (step 1), so s is neither
   s₁ nor its T_u mate (arc_constant; the mate is «⟨p.cell, (T p.cell).mate p.side⟩»[M2:TurmiteLean/TilingConnectivity.lean:5]).
   arcEntry_pair at the tile T_u x, «(arcEntry odd t s = (entryPair odd).1 ∧ arcEntry odd t u = (entryPair odd).2) ∨»[M2:TurmiteLean/Parity/Symbols.lean:120]
   or the swapped order (line 121), with «arcEntry odd t s = s ∨ arcEntry odd t s = t.mate s»[M2:TurmiteLean/Parity/Symbols.lean:104]
   and arc_constant, puts δ = 1 and δ = 0 on the two entry sides: changeMask δ x, i.e. x ∈ M. zero_below,
   «∀ k, k < τ → ∀ x, returnMask i j x → visitCount (lapIter (i + k) Parity.blank) x = 0»[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:99],
   contradicts vc_{u+k} x > 0. So vc_{u+k} x = 0 for every k < ρ; not_exchanged_of_zero and tiling_lap_of_not,
   «tiling (lapSymbols σ) x = tiling σ x»[M2:TurmiteLean/Parity/Lap.lean:144], with lapIter_succ' give
   T_{u+k+1} x = T_{u+k} x, and induction on k ≤ ρ gives T_r x = T_u x.
8. **T_u.CurveConnected q★ ⟨y, b⟩** (fourth conjunct). KT: connected_iff_of_agree at T = T_u, T' = T_r, p = q★,
   premise step 7, gives «T'.CurveConnected p q ↔ T.CurveConnected p q»[M2:TurmiteLean/Parity/ContactPersistence.lean:49]
   for every q; step 6 and curve_equivalence (symmetry) give the left side at q = ⟨y, b⟩.
9. **δ ⟨y, b⟩ = 1** (third conjunct). KT: component constancy (step 1) at step 8.
10. **δ = 0 on the traversed arc.** KT: vc_r y = 1 and gammaCell_iff give a side s₀ with OnGamma σ_r ⟨y, s₀⟩;
   «OnGamma σ ⟨x, (tiling σ x).mate s⟩ ↔ OnGamma σ ⟨x, s⟩»[M2:TurmiteLean/Parity/Lap.lean:50] puts the whole T_r arc
   of s₀ on Γ_r, where δ = 0 (labelDifference_zero_on_gamma, k = ρ). y is incident to C★ (step 8), so T_r y = T_u y
   (step 7): the traversed arc is a T_u arc of y, and b lies on the other one.
11. **SinglePass u v ρ y** (first conjunct). NP from KT; EP agreement: claim A, «a cell of C★ passed by the lap u + ρ is a first-contact cell with its support arc on C★»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:57].
   δ ⟨y, b⟩ = 1 and δ ⟨y, s₀⟩ = 0, so, as in step 7, y ∈ M; with vc_{u+ρ} y = 1 (step 6, r = u + ρ) this is the
   definition «returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1»[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:53]
   at k = ρ.
12. **0 ≤ y.2** (second conjunct). KC: «theorem topRight_cell_not_connected_lower_support»[M2:TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:121],
   at c★ with its top-right conjunction (A.1), y, b (step 9) and s = south, would contradict step 8 if y.2 ≤ -1; so
   0 ≤ y.2 (NP, integers). This is why lower-row separation forces the sharing contact into a row ≥ 0.
13. **Parity.** KT: gap_bound_parity, «(hτ : FirstSinglePass i j τ) : i + τ + 2 + τ % 2 ≤ j»[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:144],
   with v = u + ρ + 2 forces ρ % 2 = 0: equality requires even ρ, and ρ = 4 gives v = u + 6;
   «(hτ : FirstSinglePass i j τ) : 3 ≤ τ»[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:169] makes ρ = 4
   the least case. For odd ρ the same theorem gives the parity-adjusted bound u + ρ + 3 ≤ v, a different bound:
   equality never holds there, and nothing here concerns odd ρ or v ≥ u + ρ + 3.

Steps 8, 9, 11 and 12 give the displayed conclusion for this y and b.

### A.3 What it gives, and what not

«The conclusion supplies some sharing contact at each pair satisfying equality.»[C:43] At each pair satisfying
(H=), given P★: a first-contact cell y in a row ≥ 0, passed once and exchanged by the lap r, with a support
half-edge ⟨y, b⟩ on C★. «Existence of an actual pair, sharing for a prescribed upper contact, and the general same-side case remain open.»[C:43]
The y found is some cell, not a prescribed one; for v > u + ρ + 2 step 3 does not apply, and nothing is derived
there about a first-contact cell in a row ≥ 0. «The argument supplies no base anchor, terminal-pair exclusion or identification c★ = x.»[C:43]

### A.4 Hypotheses actually used

- v = r + 2: step 3 only (step 13 reads it).
- FirstSinglePass u v ρ: steps 2, 4, 7, 10 (labelDifference_zero_on_gamma, zero_below) and 13; and A.1's c★,
  through the statement of topRight_cell_ne_first_contact.
- P★ (EP): directly steps 1, 2 and 4; through them steps 3 and 5–12; not step 13.
- u < v: steps 2, 12, 13 and A.1. u % 2 = 1, v % 2 = 1 and BlankReturnDataEq u v: steps 1, 2, 4, 7 and 9–13, and A.1.
- 4 ≤ ρ and ¬ BlankReturnDataEq (u + 2) (v + 2): never; under (H=), 4 ≤ ρ follows (step 13).

## Part B — the two replacement passages (the commission's §3)

### B.1 Parent §2, line 29, “a sweep of y's support arc”

(i) The affected clause, cut by script:

«Its private proof: singlePass_later_lap takes a δ = 1 side of y (line 204), finds it on an origin curve before v (line 208), excludes the laps up to u + ρ (line 226) and gives `u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y`[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:201], a sweep of y's support arc;»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:29]

(ii) Not supported. The private statement, FirstContact.lean:199–201, exports only
«u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y»[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:201].
Its proof chooses one entry side s with «∃ s : Side, labelDifference u v ⟨y, s⟩ = 1»[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:204]
and finds the half-edge ⟨y, s⟩ on an origin curve, «∃ m, m < v - u ∧ OnGamma (lapIter (u + m) Parity.blank) ⟨y, s⟩»[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:208];
nothing places the other half-edge of y's T_u support arc on Γ_j. T_j may pair s differently: a lap that exchanges
y switches its tile, «tiling (lapSymbols σ) x = (tiling σ x).switch»[M2:TurmiteLean/Parity/Lap.lean:148], and
«theorem switch_partner_distinct (t : Tile) (s : Side) : t.switch.mate s ≠ t.mate s»[M2:TurmiteLean/TruchetTiles.lean:30];
the lap u + ρ passes y once and exchanges it iff its symbol is odd, «Exchanged σ x ↔ parity (σ x) = 1»[M2:TurmiteLean/Parity/Lap.lean:168],
and «No source read fixes these parities»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:61].

(iii) Replacement (from "Its private proof:" to the semicolon):

> Its private proof: the private singlePass_later_lap states «u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y»[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:201]
> (KT, private), a positive visit count at y on some later lap j and nothing about arcs. Its proof chooses an entry
> side s of y with δ ⟨y, s⟩ = 1 (line 204), finds the half-edge ⟨y, s⟩ on Γ_{u+m} for some m < v − u (line 208),
> excludes m ≤ ρ (line 226) and reads the visit count off Γ_j, j = u + m (line 224). T_j may pair s with another
> side than T_u does (KT: Lap.lean:147–148 and TruchetTiles.lean:30; whether a lap exchanges y is not decided by
> any source read), so the proof places the half-edge ⟨y, s⟩ on Γ_j, not y's T_u support arc. A deduction that
> needs a prescribed side b with δ ⟨y, b⟩ = 1 applies the same fixed-half-edge argument to ⟨y, b⟩
> (historyParity_blank_const_off_gamma and labelDifference_zero_on_gamma, Bounds.lean:69 and 93; NP), which gives a
> lap strictly between u + ρ and v with ⟨y, b⟩ on its origin curve, not necessarily j;

(iv) Check, sentence by sentence. 1: FirstContact.lean:199–201 (statement, private). 2: lines 202–207 (s is one of
the two entry sides compared by the mask conjunct), 208–221, 223–228, with 224 for the visit count. 3: the two KT
statements quoted in (ii); "not decided" is the parent's line 61, the parity of exchanged_single_iff (Lap.lean:167).
4: step 2 of Part A, run for ⟨y, b⟩ instead of q★; no source compares the two laps. Attribution kept: the statement
is the private declaration's, the chosen side and the curve are its proof's, the fixed-half-edge use is new (NP).

### B.2 Parent §5, lines 71–75, “equivalently, the lap u + ρ passes a cell of C★”

(i) The affected clauses, cut by script:

«Separation: derived on paper for every admissible pair and every first-contact y in a row ≤ −1 (S2, S3); at most the upper member of each mirror pair can share (S5).»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:71]

«First unsupported implication, for the separation: from a first-contact cell y with 0 ≤ y.2 and its support arc on C★ (equivalently, the lap u + ρ passes a cell of C★) to a contradiction with (H) or with c★'s single departure.»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:71]

«Given δ(q★) = 1, (S) is equivalent to: no cell carrying a half-edge of C★ has positive visit count in lapIter (u + ρ) Parity.blank (NP, claim A).»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:73]

«given δ(q★) = 1, equivalently some cell carrying a half-edge of C★ has positive visit count in lapIter (u + ρ) Parity.blank.»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:75]

«the version for every first-contact y fails (S5).»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:75]

(ii) Not supported as written. The parenthesis of line 71 equates a condition on a named y (its support half-edges
on C★) with an existential condition on the lap u + ρ. Claim A gives, at a fixed admissible pair and given
δ(q★) = 1, only: a passed cell of C★ is some first-contact cell with a support half-edge on C★ (parent line 57);
for a named y the sources give one direction, sharing ⇒ vc_{u+ρ} y = 1 (Contact.lean:53). The equivalences of lines
73 and 75 hold pair by pair, at a pair where δ(q★) = 1; the direction from (S) also needs the separation, since (S)
speaks only of rows ≥ 0. The mirror sentences of lines 71 and 75 rest on S4 and S5 (lines 45, 47), which argue at a
given admissible pair; "fails" presupposes such a pair, and none is exhibited.

(iii) Replacements, in order (sentence numbers for (iv)):

> [for the first clause of line 71] (R1) Separation: derived on paper for every admissible pair and every
> first-contact y in a row ≤ −1 (S2, S3), and kernel-checked in this milestone, for every cell y in a row ≤ −1 and
> every side b with δ ⟨y, b⟩ = 1 and without FirstSinglePass, as «theorem topRight_cell_not_connected_lower_support»[M2:TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:121]
> (KC). (R2) At a given admissible pair, a first-contact cell and its mirror, also a first-contact cell (S4), are
> not both connected to q★ through support half-edges (S5), and the one in a row ≤ −1 is connected through none
> (KC): at that pair only the member in a row ≥ 0 can share.

> [for the second clause of line 71] (R3) First unsupported implication, for the separation: from a first-contact
> cell y with 0 ≤ y.2 and a side b with δ ⟨y, b⟩ = 1 and T_u.CurveConnected q★ ⟨y, b⟩ to a contradiction with (H)
> or with c★'s single departure. (R4) For a named y, such a b makes y a cell incident to C★ passed by the lap u + ρ
> (vc_{u+ρ} y = 1). (R5) At a fixed admissible pair, given δ(q★) = 1, some first-contact cell y with 0 ≤ y.2 has
> such a side b if and only if some cell x incident to C★ has 0 < visitCount (lapIter (u + ρ) Parity.blank) x (NP:
> from left to right x = y; from right to left claim A makes x a first-contact cell with a support half-edge on C★,
> «∀ x, (returnMask i j x ∧ 0 < visitCount (lapIter (i + τ) Parity.blank) x) ↔ SinglePass i j τ x»[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:153],
> and the separation puts x in a row ≥ 0). (R6) A visit at a cell x incident to C★ supplies x as such a cell; it
> does not show that a prescribed first-contact cell shares.

> [for line 73] (R7) Given δ(q★) = 1, at each fixed admissible pair (S) holds there exactly when no cell x incident
> to C★ has 0 < visitCount (lapIter (u + ρ) Parity.blank) x (NP, claim A and the separation).

> [for the first clause of line 75] (R8) given δ(q★) = 1, at each fixed admissible pair (C) holds there exactly when
> some cell x incident to C★ has 0 < visitCount (lapIter (u + ρ) Parity.blank) x, the y of (C) being such an x, not
> a prescribed first-contact cell.

> [for the second clause of line 75] (R9) at a given admissible pair the version for every first-contact y fails
> there: FirstSinglePass supplies a first-contact cell, it or its mirror (S4) lies in a row ≤ −1, and that cell has
> a support half-edge («theorem singlePass_support_side»[M2:TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:153], KC)
> but none connected to q★ (KC, the separation theorem; on paper S5).

(iv) Check, sentence by sentence. R1: parent lines 43 and 71 (S2, S3, the paper derivation, the parent's NP); the
module's theorem (KC), whose hypotheses are listed in A.2. R2: S4 (parent line 45: «SinglePass u v ρ y ↔ SinglePass u v ρ (ςy)»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:45],
EP), S5 (line 47, EP); the KC theorem at s = south. R3: parent line 71 in half-edge form; the half-edges of y's T_u
support arc are its sides with δ = 1. R4: Contact.lean:53. R5: as Part A steps 7 and 11 (claim A re-derived, NP,
EP agreement line 57), mask_positive_iff_singlePass (KT), the KC theorem; the δ = 1 at ⟨x, s⟩ rests on δ(q★) = 1.
R6: R5's right-to-left direction yields x itself; no source gives the converse for a named y. R7, R8: the instances
at one pair of (S) and (C) as the parent states them (lines 73, 75), with R5. R9: Contact.lean:57 (FirstSinglePass
supplies a cell), S4 (EP), «def reflectCell (c : Cell) : Cell := (c.1, -1 - c.2)»[M2:TurmiteLean/Parity/Reflection.lean:45]
(of y and its mirror one is in a row ≤ −1), the two KC theorems. Attribution kept: S2–S5 and claim A stay the
parent's, M's mirror invariance the plateau report's (through S4), the Lean statements KT or KC; only the
pair-by-pair quantifiers and R5's assembly are new (NP).

Note, outside the replacements: Part A adds, at a pair satisfying (H=) and given P★, a first-contact cell of the
kind R5 and R8 speak of (NP).
