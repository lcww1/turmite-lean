# Correction note v1: component K and anchor E

Keyed to B3, B4, B5, B7, B8, B9 and B10 of docs/m2_focused_archive_guard_component_k_anchor_e_report.md at c03ea00f (Part B, lines 180–401). Sources: the Lean files at c03ea00f, read by name; nothing was run or evaluated.

**Sources against the commission:** no difference found. One precision: the visitedness oracle of the common package is not a premise of E_recognised.

## 0 Setting

(H), retained in full: `ordered odd blank returns u < v, BlankReturnDataEq u v, FirstSinglePass u v ρ and failure of the immediate +2 slide`[C:25].
- x is the selected witness: for ρ = 3 a contact cell (SinglePass u v 3 x); for ρ ≥ 4 the mask cell that terminal_alternatives places on a lap-(u + 3) companion.
- s is the role side, b a side off the arc of s, and K the T_u curve through ⟨x, b⟩.
- δ is `noncomputable def labelDifference (i j : Nat) : Labels :=`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:51] at (u, v), that is h_u + h_v with h_r = historyParity Parity.blank blank_blockAligned r.
- Status words: KT, EP (here: a deduction of the report at c03ea00f), NP, OPEN. A paper deduction is never called proved.

## 1 The five corrections

### (1) B5/B10 — common data

**Superseded.** B5: `The traversal premises are shared between the histories once one record and one oracle serve both returns, which is`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:291] `not established (NP, subagent).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:292] B10: `Whether one record and one oracle serve both returns.`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:393]

**Corrected** (KT, at i = u, j = v). From the base-return equalities alone, `theorem commonPackage_of_blankReturnDataEq : ∀ (i j : Nat), BlankReturnDataEq i j →`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:115] gives one stored record R and one oracle pair:
- the rotor oracle `(o : {c : Cell // ¬ R.Material c} → Rotor)`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:116];
- the visitedness oracle `(ov : {u : Cell // ¬ R.erase.NDom u} → Bool)`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:117];
- each correct at both returns: `RealisesArcs R blank i ∧ RotorOracleCorrect blank blank_blockAligned i R o ∧`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:118], the same at j (line 120), and visitedness at i and j (lines 119, 121).

In `theorem E_recognised`[M2:TurmiteLean/Parity/DecisionAnchor.lean:287] this discharges `(hR : RealisesArcs R σ₀ i)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:287] and `(ho : RotorOracleCorrect σ₀ hb i R o)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:288] for i = u and i = v, with the same R and o (σ₀ = blank, hb = blank_blockAligned). No premise mentions the visitedness oracle.

Still needed:
- `(hv : ValidContext σ₀ i ctx)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:289];
- an entry at the cell, `(hcell : e.cell = ctx.cell)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:290];
- distinct from the normalised start, `(hne : e ≠ normalise R o ctx.start)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:291];
- connected to that start in the base tiling, `(hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start e)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:291].

**Reason.** The bridge's converse supplies, from the base-return equalities alone, what B5 and B10 left open.

### (2) B4/B5 — the valid context at x

**Superseded.**
- B4: `Its role arc carries δ = 0, so x supplies no E anchor (NP, both).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:264] and `connectivity fails at x (NP, session, checked).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:266]
- B4: `The base data force no such cell, no valid context on K and no anchor encounter (NP, both).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:275]
- B5: `is the domain together with a role side`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:283] `off whose arc the start lies (the other arc).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:284]

**Corrected** (NP, from the statements cited).

The context. Take ctx = ⟨kind, x, b⟩ (`structure DecisionContext where`[M2:TurmiteLean/Parity/DecisionAnchor.lean:148]: kind, cell, other). Its start is `⟨ctx.cell, ctx.other⟩`[M2:TurmiteLean/Parity/DecisionAnchor.lean:154] = ⟨x, b⟩, on K by the choice of K. `def ValidContext`[M2:TurmiteLean/Parity/DecisionAnchor.lean:174] asks `ctx.Domain σ₀ i ∧ ∃ r, ctx.RoleSide σ₀ i r ∧ ctx.OtherArc σ₀ i r`[M2:TurmiteLean/Parity/DecisionAnchor.lean:175].

- **ρ = 3: node 7, history u.**
  - Domain: `passCount σ₀ (i + 3) y = 1 ∧ ¬ GammaCells σ₀ (i + 2) y ∧ ¬ K2 σ₀ i y`[M2:TurmiteLean/Parity/DecisionDomains.lean:190]. The pass is SinglePass's `visitCount (lapIter (i + k) Parity.blank) x = 1`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:53] at k = 3; F3's forward branch proves the two exclusions for a contact cell (SlideFailure.lean:73–77).
  - Role side: `def DecisionContext.RoleSide`[M2:TurmiteLean/Parity/DecisionAnchor.lean:163], here `| .node7 => OnGamma (lapIter (i + 3) σ₀) ⟨ctx.cell, r⟩`[M2:TurmiteLean/Parity/DecisionAnchor.lean:165]. One exists: `∃ a, OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩ ∧`[M2:TurmiteLean/Parity/DecisionDomains.lean:209].
  - Each such side lies on a lap-(u + 2) companion: node7_role_arc gives `∃ x u, SiteAt σ₀ (i + 2) x u ∧`[M2:TurmiteLean/Parity/DecisionDomains.lean:227]. SiteAt is `AttachedAt (lapIter j σ₀) x u`[M2:TurmiteLean/Parity/DecisionDomains.lean:54], and OnCompanion is `∃ x u, AttachedAt σ x u ∧`[M2:TurmiteLean/Parity/Companions.lean:35] a connection.
- **ρ ≥ 4: node 11, history u.**
  - Domain: `def Node11Domain (i : Nat) (z : Cell) : Prop := PiDomain σ₀ (i + 2) z ∧ ¬ K2 σ₀ i z`[M2:TurmiteLean/Parity/DecisionDomains.lean:193]. F3's forward branch proves it for the alternative's mask cell (SlideFailure.lean:78–89; zero_below at offsets 2 and 3 < ρ).
  - Role side: `| .node11 => AttachedArcs σ₀ (i + 3) ⟨ctx.cell, r⟩`[M2:TurmiteLean/Parity/DecisionAnchor.lean:166], where AttachedArcs is `OnCompanion (lapIter j σ₀) p`[M2:TurmiteLean/Parity/DecisionDomains.lean:58]: any side of x on that companion.
- **Off-arc relation, both kinds.** `def DecisionContext.OtherArc`[M2:TurmiteLean/Parity/DecisionAnchor.lean:169] is `ctx.other ≠ r ∧ ctx.other ≠ (tiling (lapIter (i + 3) σ₀) ctx.cell).mate r`[M2:TurmiteLean/Parity/DecisionAnchor.lean:170]: it is taken in T_{u+3}. The laps u to u + 2 leave x untouched (`theorem tile_unchanged_of_untouched`[M2:TurmiteLean/Parity/DecisionDomains.lean:245]), so its tiles in T_u, T_{u+2} and T_{u+3} coincide, and F2's other arc (in T_{u+k}) is the context's.
- **History v**, only conditionally (EP): the same context is valid at v if the report's transfers hold. These are the domains (B6), and the agreement of Γ_{v+3}, the lap-(v + 3) companions and T_{v+3} with those at u (B1, B5).

The values. F2, `theorem returnMask_arcs_before_firstSinglePass`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:135], at k = 2 (ρ = 3) or k = 3 (ρ ≥ 4), applies to every role side r, which satisfies `(hs : OnCompanion (lapIter (u + k) Parity.blank) ⟨x, s⟩)`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:138]. It gives `labelDifference u v ⟨x, s⟩ = 0 ∧`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:139] and, off the arc, `labelDifference u v ⟨x, b⟩ = 1)`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:143]. So the role arc has δ = 0, and the start, on K, has δ = 1.

Why recognition fails even with the valid context and common oracles.
1. hR and ho hold by (1), and hv by the context.
2. E_recognised would then give `(tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, r⟩`[M2:TurmiteLean/Parity/DecisionAnchor.lean:293].
3. But δ is admissible (`theorem labelDifference_admissible`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:59]), hence `(h : (tiling σ).CurveConnected p q) : δ p = δ q`[M2:TurmiteLean/Parity/AdmissibleChange.lean:147] on T_u. So ⟨x, b⟩ (δ = 1) is not connected to ⟨x, r⟩ (δ = 0). T_v = T_u through the equal rotors, so the same holds at v.
4. The premise that fails is the entry premise. By `theorem entry_other_arc`[M2:TurmiteLean/Parity/DecisionAnchor.lean:255], every entry at x other than the normalised start enters the role arc, so none satisfies hconn.

Validity does not fail, so B4's "no valid context on K" is withdrawn. Claims about other decision cells stay within B4 (`An arbitrary decision cell z on K.`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:267]) and B7's case verdict.

**Reason.** B4 and B5 asserted the failure without exhibiting the context or naming the tiling of the off-arc relation. B4 also denied the valid context that (H) supplies at u.

### (3) B9/B10 — reflection and CL3

**Superseded.**
- B10: `The reflection symmetry of δ.`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:395]
- B9 lists under `(prose only; no Lean written):`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:377] the item `CL3: δ q = 1 ⟹ ¬ MeetsLine q (subagent).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:382]
- B4 and B7 give line avoidance a paper status: `So K, and every curve of supp δ, misses the line (NP, subagent; the`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:258] and `anchor of the library decides K at u or at v (NP, both; D: subagent).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:348]

**Corrected.**
- δ is the classification's difference. labelDifference is the sum of the two labels, `labels, written exactly as in`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:50] blank_returns_classification, and `exact (blank_returns_classification i j hi hj hV hrot hrec).1`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:62] type-checks against it.
- `theorem blank_returns_classification (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1)`[M2:TurmiteLean/Parity/ReflectionReturns.lean:162] takes (H)'s oddness and the three conjuncts of `def BlankReturnDataEq (i j : Nat) : Prop :=`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:57], in the same orientation (lines 163–166). At (u, v) it gives (KT):
  - reflection: `(∀ q, historyParity blank blank_blockAligned i (reflectHalfEdge q) +`[M2:TurmiteLean/Parity/ReflectionReturns.lean:171] … (lines 172–173), that is δ(reflectHalfEdge q) = δ(q);
  - the line: `(∀ q, MeetsLine (tiling (lapIter i blank)) q →`[M2:TurmiteLean/Parity/ReflectionReturns.lean:174] δ(q) = 0, in the base tiling T_u.
- CL3, δ(q) = 1 ⟹ ¬ MeetsLine (T_u) q, is the contrapositive of the second conjunct. It is an immediate corollary (NP, one step), not a new proof obligation. Reflection symmetry is no longer open, and every curve of supp δ misses the mirror line by that conjunct.

**Reason.** Both are conjuncts of an inherited KT theorem whose hypotheses (H) supplies exactly.

### (4) B3/B7 — the witness at ρ = 4

**Superseded.** B3: `a witness need not be a contact cell, since the node-11 domain asks no pass at`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:246]

**Corrected.**
- **Established** (NP, from KT): at ρ = 4 every contact cell x is a node-11 mask witness.
  - SinglePass puts x in M: `returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:53].
  - `theorem contact_cell_on_companion`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:88] at τ = 4 gives `CompanionCell (lapIter (i + (τ - 1)) Parity.blank) x ∧`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:91] and the two exclusions (lines 92–93). Together these are `AttachedCells σ₀ (i + 1) x ∧ ¬ GammaCells σ₀ i x ∧ ¬ GammaCells σ₀ (i + 1) x`[M2:TurmiteLean/Parity/DecisionDomains.lean:65] at i = u + 2.
  - ¬ K2 holds by original_mask_avoids_K2, used as at SlideFailure.lean:80.
- **Unproved** (OPEN): the converse, that every node-11 mask witness at ρ = 4 is a contact cell.
- **The definition settles nothing.** Node11Domain (line 193 above) is silent on the lap at u + 4. That leaves the converse undecided, but it supplies no reachable non-contact witness: nothing derived from (H) yields a cell of M in Node11Domain u that the lap at u + 4 does not pass exactly once.
- **The F3 witness is existential** (`∃ x : Cell, returnMask u v x ∧`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:67]). The selected x is a witness only through the premises: SlideFailure.lean:73–77 at ρ = 3, and lines 78–89 for terminal_alternatives' mask cell at ρ ≥ 4. It is not identified with F3's x, and B3's `The selected x is a witness by choice; it is not identified with the`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:244] existential one stands.

**Reason.** B3 drew from the definition's silence a possibility that no premise supplies.

### (5) B8 — the history swap

**Superseded.** B8: `By the u ↔ v symmetry, deriving a one-history value of h on K would give (E_K).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:370]

**Corrected.** A swap argument yields (E_K) only if it shows three things.
1. **The derivation runs in both orientations.** (H) is ordered: u < v enters through `(hij : i < j)`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:139] of firstSinglePass_exists and `(hij : i < j)`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:187] of terminal_sliding. Each use needs a substitute, which B1's symmetry of the other hypotheses (NP) does not give.
2. **Both orientations identify the same K.** The witness is chosen asymmetrically: SinglePass reads the laps `of the lower segment, the lap of`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:14] u + k, and in F3 `Both decision domains are taken at the base return`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:21] u. A swapped derivation selects from v's laps and may reach another cell and another curve.
3. **It forces the same value there.**

At ρ = 3 the value is bound to one history.
- `theorem node7_exchange_history`[M2:TurmiteLean/Parity/DecisionDomains.lean:296] gives `ExchangeSet σ₀ (i + 3) y ↔ historyParity σ₀ hb i ⟨y, b⟩ = 1`[M2:TurmiteLean/Parity/DecisionDomains.lean:299].
- By `theorem exchange_decisions_opposite`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:146], exactly one of the laps at u + 3 and v + 3 exchanges the contact cell: `(Exchanged (lapIter (i + τ) Parity.blank) x ↔ ¬ Exchanged (lapIter (j + τ) Parity.blank) x)`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:149].
- So h_w⟨x, b⟩ = 1 in the exchanging history w. Renaming u and v does not move the exchange, and the other history carries 0 on K because δ⟨x, b⟩ = 1. The label 1 in the exchanging history alone gives no value 1 in the other history.

**Reason.** B8 treated the symmetry of the hypothesis list as a symmetry of the derivation.

## 2 Sentences of Part B superseded

| Section | Line | First words | By | Kind |
|---|---|---|---|---|
| B2 (not keyed) | 222 | b is a side off the arc of s | (2) | INCOMPLETE: tiling unstated |
| B3 | 246 | a witness need not be a contact cell | (4) | TOO STRONG |
| B4 | 257–259 | D. By blank_axis_zero | (3) | INCOMPLETE: a KT conjunct given as NP |
| B4 | 264–266 | x. Its role arc carries δ = 0 | (2) | INCOMPLETE: no context, premise unnamed |
| B4 | 275 | What the data force. The base data force | (2) | WRONG: a valid context on K exists at u |
| B5 | 283–285 | The context. ValidContext is the domain | (2) | INCOMPLETE: OtherArc is taken in T_{i+3} |
| B5 | 291–292 | The traversal premises are shared | (1) | WRONG |
| B7 | 347–348 | Under (H), for every decision cell | (3) | INCOMPLETE: D's status |
| B8 | 370 | By the u ↔ v symmetry | (5) | WRONG |
| B9 | 382 | CL3: δ q = 1 | (3) | WRONG: listed as a candidate lemma |
| B10 | 393 | Whether one record and one oracle | (1) | WRONG |
| B10 | 395 | The reflection symmetry of δ | (3) | WRONG |

That is 12 sentences: 6 WRONG, 1 TOO STRONG, 5 INCOMPLETE.

## 3 The corrected verdict

`The missing implication is (H) ⇒ h_u⟨x,b⟩ = h_v⟨x,b⟩, which would contradict δ⟨x,b⟩ = 1.`[C:33] It is OPEN for ρ = 3, ρ = 4 and ρ ≥ 5. `No terminal pair is excluded.`[C:33]

Retained as conditional paper results (EP: deductions of the report at c03ea00f, each conditional on (H)):
- K persists as a curve through offset ρ (B6, "Persistence derived from (H)", lines 302–311).
- Node-7 E cannot decide K (B6, "The endpoint", lines 295–297).
- Node-11 E on K at ρ = 3 can occur in at most the label-1 history (B6, "The contact lap at ρ = 3", lines 315–323; B7, ρ = 3).
- For ρ ≥ 4 neither base return has a library anchor on K (B7, ρ = 4 and ρ ≥ 5, lines 344–354). Its D link now rests on (3).
- Each curve in the support of δ is anchor-free at its own label-0 return, and for ρ ≥ 4 at both base returns (B7, "One history", lines 355–357).

Left for the later review decision: whether reachability forces an anchor on a support curve at either return.

Open: anchor completeness; the even ρ ≥ 6 contact-witness question; the converse in (4).

## 4 What I could not establish, and where I was unsure

- **Validity at v** rests on the report's transfers (EP), which I did not re-derive.
- **original_mask_avoids_K2** is cited at its uses (SlideFailure.lean:76, 80); its declaration in ShiftedData.lean was not read.
- **Parity.blank = blank.** I rely on this as B10 reads it. δ's identification is kernel-checked by Shadow.lean:62 for the first conjunct only; the two conjuncts in (3) use the same unfolding.
- **SiteAt and OnCompanion** are identified from their definitions (DecisionDomains.lean:54, Companions.lean:34–35).
- **The refusal.** This note was written after a harness refusal of one search, which was dropped. Every Lean file cited was read by name with the Read tool.
