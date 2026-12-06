# M2: the equality case v = u + ρ + 2 (a paper corollary) and two replacement passages — paper_v1

Blind first version by the Phase 1b subagent, from the sources only (log:
/private/tmp/claude-501/s/287161708042/scratchpad/lrs/steps_log.txt). No Lean, Lake, verifier, exporter or nanoda was
run for it; nothing was evaluated.

Status, per step: KC, kernel-checked by the pinned Lean in this milestone (only the two theorems of
TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean); KT, an existing declaration whose statement was read
(its proof not re-checked; private where said); EP, an earlier report's paper deduction, never called proved; NP, a
new paper deduction, never called proved; OPEN. A quotation in guillemets followed by [M2:path:n] is verbatim from
line n of that repository file (n-m: the lines joined by single spaces) in this milestone's tree, 487ffcd1 plus the
new module (7a95453d lacks only the parent and its record); followed by [K:n], verbatim from line n of the
commission as the session extracted it (53 lines, sha256 8d37eba1…; its record,
docs/m2_lower_row_separation_equality_case_instruction_verbatim.md, holds them as lines 10–62, as I saw in Phase 1,
so K:n is record line n + 9). The replacement passages of Part B, written in
the parent's style, put quotations in backticks before the same tags. Parent:
docs/m2_top_right_first_contact_shared_base_curve_audit.md. Note: docs/m2_rho_ge_four_audit_corrections_note.md.
σ_k = lapIter k Parity.blank, T_k = tiling σ_k, Γ_k its origin curve,
«def OnGamma (σ : SymbolField) (p : LatticeHalfEdge) : Prop := (tiling σ).CurveConnected axisEdge p»[M2:TurmiteLean/Parity/Lap.lean:27];
vc_k = visitCount σ_k, h_k = historyParity Parity.blank blank_blockAligned k, M = returnMask u v,
δ = labelDifference u v (so δ q = h_u q + h_v q); a first-contact cell is a y with SinglePass u v ρ y, a support
half-edge a q with δ q = 1.

## Part A — the shared-curve corollary (the commission's §2)

### A.1 Statement

(H=): «Fix an admissible pair as above, set r = u + ρ and assume v = r + 2.»[K:26] "As above" (§1): u % 2 = 1,
v % 2 = 1, u < v, BlankReturnDataEq u v, FirstSinglePass u v ρ.

c★ is the cell that topRight_cell_ne_first_contact (KT) chooses at this pair before any y, the cell to which the
contract applies topRight_cell_not_connected_lower_support (KC). TopRight F fixes it (NP: equal rows by the row
maxima, then equal columns; EP, a «short paper argument»[M2:docs/m2_top_right_cell_first_contact_report.md:252]), so
it is the note's «top-right cell of the footprint of [t_u, t_v)»[M2:docs/m2_rho_ge_four_audit_corrections_note.md:15].

q★ = ⟨c★, Side.south⟩. C★ is the set of half-edges p with (tiling σ_u).CurveConnected q★ p: the class of q★ for
«Equivalence T.CurveConnected»[M2:TurmiteLean/TilingConnectivity.lean:18], i.e. (tiling σ_u).curveComponent q★
(line 20). A cell x is incident to C★ if ⟨x, s⟩ ∈ C★ for some side s.

Conclusion: «∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ δ ⟨y,b⟩ = 1 ∧ Tᵤ.CurveConnected q★ ⟨y,b⟩.»[K:28-29]
Status: NP, conditional on (H=) and on the EP premise P★ (step 0). No pair satisfying (H=) is exhibited or excluded.

### A.2 Declarations and steps

Declarations read in this phase (path and first line; the hypotheses the statement has):
- topRight_cell_ne_first_contact, TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:262 (KT; private
  lemmas in its proof): odd u and v, u < v, BlankReturnDataEq u v, FirstSinglePass u v ρ.
- topRight_cell_not_connected_lower_support, TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:121
  (KC): odd u and v, u < v, BlankReturnDataEq u v, c top-right, y.2 ≤ -1, labelDifference u v ⟨y, b⟩ = 1; any s.
- TurmiteLean/Highways/PlateauSeparation/Shadow.lean: labelDifference (51), returnMask (55), definitions;
  labelDifference_admissible (59): odd i and j, BlankReturnDataEq i j.
- TurmiteLean/Parity/AdmissibleChange.lean: the field arc_constant (67); changeMask (78), a definition;
  AdmissibleChange.constant_on_connected (146): an admissible δ and
  «(h : (tiling σ).CurveConnected p q) : δ p = δ q»[M2:TurmiteLean/Parity/AdmissibleChange.lean:147].
- TurmiteLean/Highways/PlateauFirstContact/Bounds.lean: parity_one_ne_zero (62), none;
  historyParity_blank_const_off_gamma (69): only p off Γ_{i+m} for every m < n; labelDifference_zero_on_gamma (93)
  and gap_bound_parity (143): odd i and j, BlankReturnDataEq i j, FirstSinglePass i j τ (the latter also i < j).
  parity_double (TurmiteLean/Parity/Propagation.lean:30): none.
- TurmiteLean/Highways/PlateauFirstContact/Contact.lean: SinglePass (52), a definition; firstSinglePass_three_le
  (168): odd i and j, BlankReturnDataEq i j, FirstSinglePass i j τ. StoppedShadow.lean in the same folder:
  zero_below (97) and mask_positive_iff_singlePass (151): the same four.
- TurmiteLean/Parity/Companions.lean: AttachedAt (30), OnCompanion (34), GammaCell (38), definitions; gammaCell_iff
  (43): none; onGamma_lap_confined (93): only «(h : OnGamma (lapSymbols σ) p) :»[M2:TurmiteLean/Parity/Companions.lean:93].
- TurmiteLean/Parity/Lap.lean: onGamma_mate (49), none; tiling_lap_of_not (143): ¬ Exchanged σ x;
  not_exchanged_of_zero (176): visitCount σ x = 0. lapIter_succ' (TurmiteLean/Parity/Returns.lean:112): none.
- connected_iff_of_agree (TurmiteLean/Parity/ContactPersistence.lean:47): only
  «(h : ∀ q, T.CurveConnected p q → T' q.cell = T q.cell)»[M2:TurmiteLean/Parity/ContactPersistence.lean:48];
  curve_equivalence (TurmiteLean/TilingConnectivity.lean:18): none.
- TurmiteLean/Parity/Symbols.lean: arcEntry_mem (103), none; arcEntry_pair (119): two sides of a tile t that are
  neither equal nor mates in t (its hypotheses hu and hm).

Steps:

0. **P★: δ q★ = 1.** EP, the note's §1 (cited by the commission): c★ ∈ M, line 25,
   «(EP: M6, C3, line 187; EP, audit, line 36)»[M2:docs/m2_rho_ge_four_audit_corrections_note.md:25]; its support
   arc is the south–west arc of its tile in T_u = T_v, line 26, «(EP, audit, line 37)»[M2:docs/m2_rho_ge_four_audit_corrections_note.md:26];
   and «Fix q★ on that arc: δ q★ = 1.»[M2:docs/m2_rho_ge_four_audit_corrections_note.md:27] The south side lies on
   that arc. Paper only: «So δ(q★) = 1 is paper (EP) wherever used»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:31].
   Not re-derived: the note retains the reachability audit's hypotheses (its line 9, citing a record line I did not
   open); its steps 2–3 as written name none on ρ, and (H=) gives 4 ≤ ρ anyway (step 13).
1. **δ = 1 on C★.** KT: labelDifference_admissible and constant_on_connected (δ is constant on T_u components, and
   along T_u arcs by arc_constant), with P★.
2. **A lap j with r < j < v and q★ on Γ_j.** NP (EP agreement: parent line 59): the argument of the private proof
   FirstContact.lean:208–228, written there for a chosen ⟨y, s⟩, run for the fixed half-edge q★. If no m < v − u
   had q★ on Γ_{u+m}, historyParity_blank_const_off_gamma (n = v − u) would give h_v q★ = h_u q★, so
   δ q★ = h_u q★ + h_u q★ = 0 (labelDifference; parity_double), against P★ (parity_one_ne_zero). An m ≤ ρ is
   excluded by «∀ k, k ≤ τ → ∀ q : LatticeHalfEdge, OnGamma (lapIter (i + k) Parity.blank) q → labelDifference i j q = 0»[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:95].
   So j = u + m. «This uses only existence and the open interval.»[K:32] Neither the number of such laps nor the
   parent's uniqueness of j₀ is used.
3. **j = r + 1.** NP, arithmetic: r < j < v = r + 2.
4. **q★ is off Γ_r.** KT: labelDifference_zero_on_gamma at k = ρ would give δ q★ = 0, against P★.
5. **OnCompanion σ_r q★.** KT: «lapIter (k + 1) σ = lapSymbols (lapIter k σ)»[M2:TurmiteLean/Parity/Returns.lean:112]
   turns step 3 into OnGamma (lapSymbols σ_r) q★, and onGamma_lap_confined, in its stated direction, gives
   «OnGamma σ p ∨ OnCompanion σ p»[M2:TurmiteLean/Parity/Companions.lean:94] at σ_r and q★; step 4 leaves the
   second disjunct. No converse is used.
6. **y and b.** KT, definitions: «∃ x u, AttachedAt σ x u ∧ (tiling σ).CurveConnected ⟨x, u⟩ p»[M2:TurmiteLean/Parity/Companions.lean:35]
   with «visitCount σ x = 1 ∧ Exchanged σ x ∧ ¬ OnGamma σ ⟨x, u⟩»[M2:TurmiteLean/Parity/Companions.lean:31] (u a
   side there) give a cell y and a side b with vc_r y = 1, Exchanged σ_r y, ⟨y, b⟩ off Γ_r, and
   T_r.CurveConnected ⟨y, b⟩ q★.
7. **Whole-component tile agreement: T_r x = T_u x for every cell x incident to C★.** NP from KT; EP agreement:
   claim A, «So C★ keeps its tiles through T_{u+ρ} (Lap.lean:143, 176)»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:57],
   used at parent line 67. Let ⟨x, s₁⟩ ∈ C★ and k < ρ with vc_{u+k} x > 0. gammaCell_iff gives a side s with
   ⟨x, s⟩ on Γ_{u+k}, so δ ⟨x, s⟩ = 0 (labelDifference_zero_on_gamma), while δ ⟨x, s₁⟩ = 1 (step 1): s is neither
   s₁ nor its T_u mate (arc_constant). arcEntry_pair at the tile T_u x, with arcEntry_mem and arc_constant, puts
   δ = 1 and δ = 0 on the two entry sides of x: x ∈ M. zero_below,
   «∀ k, k < τ → ∀ x, returnMask i j x → visitCount (lapIter (i + k) Parity.blank) x = 0»[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:99],
   contradicts vc_{u+k} x > 0. So vc_{u+k} x = 0 for every k < ρ, and not_exchanged_of_zero, tiling_lap_of_not and
   lapIter_succ' give T_{u+k+1} x = T_{u+k} x; induction on k ≤ ρ gives T_r x = T_u x.
8. **T_u.CurveConnected q★ ⟨y, b⟩** (fourth conjunct). KT: connected_iff_of_agree at T = T_u, T' = T_r, p = q★,
   premise step 7, gives «T'.CurveConnected p q ↔ T.CurveConnected p q»[M2:TurmiteLean/Parity/ContactPersistence.lean:49]
   for every q; apply it to step 6 turned round by curve_equivalence.
9. **δ ⟨y, b⟩ = 1** (third conjunct). KT: step 1 at step 8.
10. **δ = 0 on the traversed arc.** KT: vc_r y = 1 and gammaCell_iff give a side s₀ with ⟨y, s₀⟩ on Γ_r;
   onGamma_mate puts the whole T_r arc of s₀ on Γ_r, where δ = 0 (labelDifference_zero_on_gamma, k = ρ). y is
   incident to C★ (step 8), so T_r y = T_u y (step 7): the traversed arc is a T_u arc of y, and b lies on the other.
11. **SinglePass u v ρ y** (first conjunct). NP from KT; EP agreement: «a cell of C★ passed by the lap u + ρ is a first-contact cell with its support arc on C★»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:57].
   δ ⟨y, b⟩ = 1 and δ ⟨y, s₀⟩ = 0, so, as in step 7, y ∈ M; with vc_{u+ρ} y = 1 (step 6) this is
   «returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1»[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:53]
   at k = ρ.
12. **0 ≤ y.2** (second conjunct). KC: «theorem topRight_cell_not_connected_lower_support»[M2:TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:121],
   at c★ (A.1), y, b (step 9) and s = south, contradicts step 8 if y.2 ≤ -1; so 0 ≤ y.2 (NP, integers). This is how
   lower-row separation forces the sharing contact into a row ≥ 0.
13. **Parity.** KT: «(hτ : FirstSinglePass i j τ) : i + τ + 2 + τ % 2 ≤ j»[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:144]
   with v = u + ρ + 2 forces ρ % 2 = 0: equality requires even ρ, and ρ = 4 gives v = u + 6, the least case by
   firstSinglePass_three_le (3 ≤ ρ). For odd ρ the same theorem gives the parity-adjusted bound u + ρ + 3 ≤ v, a
   different bound: equality never holds there, and nothing here concerns odd ρ or pairs with v > u + ρ + 2.

Steps 8, 9, 11 and 12 give the conclusion for this y and b.

### A.3 What it gives, and what not

«The conclusion supplies some sharing contact at each pair satisfying equality.»[K:34] At each pair satisfying (H=),
given P★: a first-contact cell y in a row ≥ 0, passed once and exchanged by the lap r, with a support half-edge
⟨y, b⟩ on C★. «Existence of an actual pair, sharing for a prescribed upper contact, and the general same-side case remain open.»[K:34]
y is some cell, not a prescribed one; for v > u + ρ + 2 step 3 does not apply, and nothing here decides there
whether a first-contact cell in a row ≥ 0 shares C★. «The argument supplies no base anchor, terminal-pair exclusion or identification c★ = x.»[K:34]

### A.4 Which step uses which hypothesis (direct uses)

- v = r + 2: step 3 (step 13 reads it).
- FirstSinglePass u v ρ: steps 2, 4, 7, 10 and 13; A.1's c★ through the statement of topRight_cell_ne_first_contact.
- P★ (EP): steps 1, 2 and 4; through them steps 3 and 5–12; not step 13.
- u < v: steps 2, 12, 13 and A.1. Odd u and v, BlankReturnDataEq u v: steps 1, 2, 4, 7 and 9–13, and A.1.
- 4 ≤ ρ and ¬ BlankReturnDataEq (u + 2) (v + 2): never; (H=) gives 4 ≤ ρ (step 13).

## Part B — the two replacement passages (the commission's §3)

### B.1 Parent §2, line 29, “a sweep of y's support arc”

(i) The affected clause, cut by script:

«Its private proof: singlePass_later_lap takes a δ = 1 side of y (line 204), finds it on an origin curve before v (line 208), excludes the laps up to u + ρ (line 226) and gives `u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y`[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:201], a sweep of y's support arc;»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:29]

(ii) Not supported: the final clause. The private statement exports only
«u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y»[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:201].
Its proof chooses one entry side, «∃ s : Side, labelDifference u v ⟨y, s⟩ = 1»[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:204],
and puts the half-edge ⟨y, s⟩ on an origin curve, «∃ m, m < v - u ∧ OnGamma (lapIter (u + m) Parity.blank) ⟨y, s⟩»[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:208];
nothing puts the other half-edge of y's T_u support arc on Γ_j. T_j may pair s differently: an exchange switches
the tile, «tiling (lapSymbols σ) x = (tiling σ x).switch»[M2:TurmiteLean/Parity/Lap.lean:148], which changes every
partner, «t.switch.mate s ≠ t.mate s»[M2:TurmiteLean/TruchetTiles.lean:30]; a lap passing y once exchanges it
exactly when its symbol is odd, «Exchanged σ x ↔ parity (σ x) = 1»[M2:TurmiteLean/Parity/Lap.lean:168], and for
the lap u + ρ the parent found that «No source read fixes these parities»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:61].

(iii) Replacement, in the parent's style, from "Its private proof:" to the semicolon:

> Its private proof: the private singlePass_later_lap states `u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y`[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:201]
> (KT), a positive visit count at y on a later lap j, and nothing about arcs. The proof chooses an entry side s with
> δ ⟨y, s⟩ = 1 (line 204), finds the half-edge ⟨y, s⟩ on Γ_{u+m} for some m < v − u (line 208), excludes m ≤ ρ
> (line 226) and reads the count off Γ_j, j = u + m (line 224). T_j may pair s with another side than T_u does
> (Lap.lean:148 and TruchetTiles.lean:30, KT; no source read decides whether y is exchanged in between), so the
> proof places the half-edge ⟨y, s⟩ on Γ_j and says nothing about ⟨y, (T_u y).mate s⟩. A deduction that needs a
> prescribed side b with
> δ ⟨y, b⟩ = 1 applies the same fixed-half-edge argument to ⟨y, b⟩ (Bounds.lean:69 and 93; NP), which gives a lap
> strictly between u + ρ and v with ⟨y, b⟩ on its origin curve, not necessarily j;

(iv) Check, sentence by sentence. 1: FirstContact.lean:199–201. 2: lines 202–228 (s is one of the two entry sides
that the mask conjunct compares, lines 202–207). 3: the statements quoted in (ii) and parent line 61. 4: step 2 of
Part A run for ⟨y, b⟩; no source compares the two laps. The statement (the private declaration's), the chosen side
and the curve (its proof's) and the fixed-half-edge use (NP) keep separate attributions.

### B.2 Parent §5, lines 71–75, “equivalently, the lap u + ρ passes a cell of C★”

(i) The affected clauses, cut by script:

«Separation: derived on paper for every admissible pair and every first-contact y in a row ≤ −1 (S2, S3); at most the upper member of each mirror pair can share (S5).»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:71]

«First unsupported implication, for the separation: from a first-contact cell y with 0 ≤ y.2 and its support arc on C★ (equivalently, the lap u + ρ passes a cell of C★) to a contradiction with (H) or with c★'s single departure.»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:71]

«Given δ(q★) = 1, (S) is equivalent to: no cell carrying a half-edge of C★ has positive visit count in lapIter (u + ρ) Parity.blank (NP, claim A).»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:73]

«given δ(q★) = 1, equivalently some cell carrying a half-edge of C★ has positive visit count in lapIter (u + ρ) Parity.blank.»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:75]

«the version for every first-contact y fails (S5).»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:75]

(ii) Not supported as written. Line 71's parenthesis equates a condition on a named y (its support half-edges on
C★) with an existential condition on the lap u + ρ. At a fixed admissible pair with δ(q★) = 1, claim A gives only
that a passed cell of C★ is some first-contact cell with a support half-edge on C★ (parent line 57); for a named y
the sources give one direction, sharing ⇒ vc_{u+ρ} y = 1 (Contact.lean:53). The equivalences of lines 73 and 75
hold pair by pair, at a pair with δ(q★) = 1, and the direction from (S) also needs the separation, since (S) speaks
only of rows ≥ 0. The mirror clauses rest on S4 and S5 (lines 45, 47), arguments at one given pair; "fails"
presupposes such a pair, and none is exhibited.

(iii) Replacements, in the parent's style (R1–R9 numbered for (iv)):

> [line 71, first clause] (R1) Separation: derived on paper for every admissible pair and every first-contact y in
> a row ≤ −1 (S2, S3), and kernel-checked in this milestone for every cell y in a row ≤ −1 and every side b with
> δ ⟨y, b⟩ = 1, without FirstSinglePass, as `theorem topRight_cell_not_connected_lower_support`[M2:TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:121]
> (KC). (R2) At a given admissible pair, a first-contact cell and its mirror, also a first-contact cell (S4), are
> not both connected to q★ through support half-edges (S5), and the one in a row ≤ −1 is connected through none
> (KC): there only the member in a row ≥ 0 can share.

> [line 71, second clause] (R3) First unsupported implication, for the separation: from a first-contact cell y with
> 0 ≤ y.2 and a side b with δ ⟨y, b⟩ = 1 and T_u.CurveConnected q★ ⟨y, b⟩ to a contradiction with (H) or with c★'s
> single departure. (R4) For a named y, such a b makes y a cell incident to C★ that the lap u + ρ passes
> (visitCount (lapIter (u + ρ) Parity.blank) y = 1). (R5) At a fixed admissible pair with δ(q★) = 1, some
> first-contact cell y has a side b with δ ⟨y, b⟩ = 1 and T_u.CurveConnected q★ ⟨y, b⟩ if and only if some cell x
> incident to C★ has 0 < visitCount (lapIter (u + ρ) Parity.blank) x (NP: rightwards x = y; leftwards claim A, with
> `∀ x, (returnMask i j x ∧ 0 < visitCount (lapIter (i + τ) Parity.blank) x) ↔ SinglePass i j τ x`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:153],
> makes x a first-contact cell with a support half-edge on C★), and such a y lies in a row ≥ 0 (the separation).
> (R6) A visit at a cell x incident to C★ supplies x itself; it does not show that a prescribed first-contact cell
> shares.

> [line 73] (R7) Given δ(q★) = 1, at a fixed admissible pair (S) holds there exactly when no cell x incident to C★
> has 0 < visitCount (lapIter (u + ρ) Parity.blank) x (NP, claim A and the separation).

> [line 75, first clause] (R8) given δ(q★) = 1, at a fixed admissible pair (C) holds there exactly when some cell x
> incident to C★ has 0 < visitCount (lapIter (u + ρ) Parity.blank) x; the y of (C) is then such an x, not a
> prescribed first-contact cell.

> [line 75, second clause] (R9) at a given admissible pair the version for every first-contact y fails there:
> FirstSinglePass supplies a first-contact cell, it or its mirror (S4) lies in a row ≤ −1, and that cell has a
> support half-edge (`theorem singlePass_support_side`[M2:TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:153], KC)
> but none connected to q★ (KC; on paper S5).

(iv) Check, sentence by sentence. R1: parent lines 41 and 43 (S2, S3, the parent's paper derivation) and 71, and
the KC theorem (hypotheses in A.2). R2: S4, «SinglePass u v ρ y ↔ SinglePass u v ρ (ςy)»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:45],
and S5 (line 47), EP; the KC theorem at s = south. R3: line 71 in half-edge form (the half-edges of y's T_u support
arc are its sides with δ = 1). R4: Contact.lean:53. R5: Part A, steps 7 and 11 (claim A re-derived, NP),
mask_positive_iff_singlePass (KT) and the KC theorem; δ ⟨x, s⟩ = 1 rests on δ(q★) = 1. R6: R5's leftward direction
yields x; no source gives the converse for a named y. R7 and R8: the one-pair instances of the parent's (S) and (C),
with R5. R9: FirstSinglePass (Contact.lean:57), S4, «def reflectCell (c : Cell) : Cell := (c.1, -1 - c.2)»[M2:TurmiteLean/Parity/Reflection.lean:45]
(of a cell and its mirror one lies in a row ≤ −1) and the two KC theorems. S2–S5 and claim A stay the parent's, the
mirror invariance of M the plateau report's (through S4), the Lean statements KT or KC; new (NP) are only the
pair-by-pair quantifiers and R5's assembly.

Outside the replacements: Part A adds, at a pair satisfying (H=) and given P★, a first-contact cell of the kind that
R5 and R8 speak of (NP).
