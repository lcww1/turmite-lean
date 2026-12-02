# The session's own note on part 2 (component K and anchor E) — CLOSED until the subagent's blind pass is frozen

Written by the orchestrating session (Claude Fable 5.2) on 2026-12-01 (its digest and the time it was frozen are in the session's clock file), from its
own reading of the sources named below (statements read at base commit b6363a65; proofs not re-read unless said).
Source reading and symbolic reasoning only; nothing evaluated. Every claim marked NP is a paper deduction of mine,
not kernel-checked. KT = an inherited kernel-checked theorem whose STATEMENT I read.

## 0 Setting (at the terminal pair; only its own premises)
u < v odd; `BlankReturnDataEq u v` (ReturnDataBridge.lean:57: equal visited sets, equal rotor fields
`∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)`, equal complete records); `FirstSinglePass u v ρ`
(Contact.lean:57); `¬ BlankReturnDataEq (u+2) (v+2)`. `terminal_sliding` (Terminal.lean:187) permits n = 0: the pair
may be the starting collision; no predecessor is assumed. ρ ≥ 3 (`firstSinglePass_three_le`, Contact.lean:168).
σ_r = lapIter r blank; T_r = tiling σ_r (Symbols.lean:37: a function of the rotors and the cell colour only);
h_r = historyParity blank blank_blockAligned r (DecisionDomains.lean:269); δ = labelDifference u v = h_u + h_v
(Shadow.lean:51); M = returnMask u v = changeMask δ (Shadow.lean:55; AdmissibleChange.lean:78: the cells whose two
arcs carry different δ).
- T_v = T_u: `field_eq_toggle` (Shadow.lean:66) with `tiling_toggleOn` (ComponentToggle.lean:105), or directly the
  rotor conjunct. This is BASE-tiling equality; it says nothing about a later tiling.
- δ is admissible at u (`labelDifference_admissible`, Shadow.lean:59): constant along T_u curves
  (`AdmissibleChange.constant_on_connected`, AdmissibleChange.lean:146), zero at EVERY side of every unvisited cell
  and of every cell of Γ_u, Γ_{u+1} and of a lap-(u+1) companion (the four zero fields, AdmissibleChange.lean:69-75).
- Up to ρ: `field_shadow_upto` (StoppedShadow.lean:70), σ_{v+k} = toggleOn σ_{u+k} M for k ≤ ρ, so T_{v+k} = T_{u+k},
  OnGamma and visit counts agree (`onGamma_toggleOn` :217, `visitCount_toggleOn` :229); `zero_below` (:97), mask
  cells have count 0 at u+k for k < ρ (STRICT); `labelDifference_shift` (:240), labelDifference (u+k) (v+k) = δ for
  k ≤ ρ+1; `labelDifference_zero_on_gamma` (Bounds.lean:93), δ q = 0 for q on Γ_{u+k}, k ≤ ρ (endpoint INCLUDED);
  `onCompanion_toggleOn` (ComponentToggle.lean:266) under count 0 on the mask: the lap-(u+k) and lap-(v+k)
  companions agree for k < ρ (STRICT: at k = ρ the hypothesis fails at the contact cells).

## 1 The witness, s, b, K, and the disputed equality
- ρ = 3: x a contact cell (`SinglePass u v 3 x`; exists by FirstSinglePass). x ∈ Node7Domain blank u (B2 of the
  terminal-contact report: count 1 at u+3; off Γ_{u+2} by `returnMask_off_origin_curves`, Shadow.lean:109; off K2_u
  by `original_mask_avoids_K2`, ShiftedData.lean:256). Its Γ_{u+3} arc a lies on a lap-(u+2) companion
  (`node7_role_arc`, DecisionDomains.lean:225). s := a, offset k = 2 < 3.
- ρ ≥ 4: x a mask cell with CompanionCell σ_{u+3} x (second alternative of `terminal_alternatives`,
  Terminal.lean:63); s a side with OnCompanion σ_{u+3} ⟨x, s⟩; offset k = 3 < ρ. For ρ = 4 a contact cell is such
  a cell (`contact_cell_on_companion`, Witnesses.lean:88, offset ρ − 1 = 3), so x MAY be chosen a contact cell; the
  existential witness of the alternative need not be one.
- F2 (`returnMask_arcs_before_firstSinglePass`, MaskArcs.lean:135) at that k: δ⟨x, s⟩ = 0, h_u⟨x, s⟩ = natParity k
  (0 for ρ = 3, 1 for ρ ≥ 4), and δ⟨x, b⟩ = 1 for every b ≠ s, b ≠ (T_{u+k} x).mate s.
- Tile transport: x has count 0 at u, …, u+k−1 (zero_below), so T_{u+k} x = T_u x (`iter_tile`, Transport.lean:140):
  b is off the arc of s in T_u as well. Fix such a b.
- K := the T_u curve through ⟨x, b⟩ = { p | (T_u).CurveConnected ⟨x, b⟩ p }. δ = 1 on K (constancy). By T_v = T_u,
  K is also the T_v curve through ⟨x, b⟩, and h_u, h_v are each constant on it (`historyParity_connected`,
  DecisionAnchor.lean:67, at u and at v).
- THE DISPUTED EQUALITY, at the named half-edge: h_u⟨x, b⟩ = h_v⟨x, b⟩. It would contradict δ⟨x, b⟩ = 1.
- K is one curve; M is a set of CELLS (those with exactly one arc in supp δ); supp δ is a union of T_u curves, of
  which K is one. A cell with both arcs in supp δ is NOT in M. K passes a mask cell on its δ = 1 arc only.

## 2 Locating F3's witness (ρ = 3, ρ = 4, ρ ≥ 5 apart)
F3 (`two_step_slide_fails_iff`, SlideFailure.lean:64): the slide fails iff ∃ x, M x ∧ (Node7Domain blank u x ∨
Node11Domain blank u x). NP:
- A mask cell in Node7Domain u has count 1 at u+3, so it is a single pass at offset 3 and ρ = 3 (minimality and
  ρ ≥ 3). For ρ = 3 the mask cells of Node7Domain u are EXACTLY the contact cells. For ρ ≥ 4 there is none.
- A mask cell in Node11Domain u is a mask cell on a lap-(u+3) companion, off Γ_{u+2}, Γ_{u+3}. For ρ ≥ 4 the two Γ
  clauses are automatic (zero_below at 2, 3) and these are exactly the second alternative's cells.
  For ρ = 3 such a cell (count 0 at u+3, on a lap-(u+3) companion of history u) is not excluded and is NOT a
  contact cell: F3's existential witness may be of this kind. The selected witness at ρ = 3 is a contact cell,
  which exists independently; nothing identifies "the" existential witness with it.
- ρ = 4: contact cells are node-11 witnesses; a node-11 witness need not be a contact cell.
- ρ ≥ 5: class argument of B6: a mask cell on a lap-(u+3) companion has h_u = natParity 3 = 1 on its δ = 0 arc; a
  contact cell has natParity (ρ+1) there. ρ odd: classes differ, the witness is NOT a contact cell. ρ even (≥ 6):
  the class does not separate; OPEN whether a witness is a contact cell.

## 3 The anchors
(B1)–(B3), (C) at u (Anchors.lean:1-29) need a cell of Γ_u, of Γ_{u+1} ∖ Γ_u, of Π_u, or an unvisited cell ON K. All
four are excluded by the zero fields (every side of such a cell has δ = 0; K has δ = 1). Same at v (the mask and
the admissibility are symmetric; T_v = T_u). Observation at u+2 (B5): at return u+2 the witness anchors the T_{u+2}
curve through its other arc — (B2) for ρ = 3 (x ∈ Γ_{u+3} ∖ Γ_{u+2}), (B3) for ρ ≥ 4 (x ∈ Π_{u+2}) — with a value
that differs between the histories; that is the record inequality terminality asserts (F1 of R_{u+2} at ρ = 3,
π of R_{u+2} at ρ ≥ 4). Fields available at u: N, the rotors, the ten record fields; all equal by hypothesis.

## 4 Anchor E: exact premises (DecisionAnchor.lean)
- node 7, history w ∈ {u, v}: `node7_E_history` (:95) needs Node7Domain blank w y; a side a with
  OnGamma σ_{w+3} ⟨y, a⟩ (an origin-curve side at w+3); a side b with (T_w).CurveConnected ⟨y, b⟩ ⟨y, a⟩ (BASE
  tiling). Conclusion h_w⟨y, b⟩ = 0.
- node 11: `node11_E_history` (:102) needs Node11Domain blank w z; f with AttachedArcs blank (w+3) ⟨z, f⟩
  (= OnCompanion σ_{w+3} ⟨z, f⟩, a fossil side attached by lap w+3, connectivity in T_{w+3}); b with
  (T_w).CurveConnected ⟨z, b⟩ ⟨z, f⟩ (BASE tiling). Conclusion h_w⟨z, b⟩ = 1.
- In context: `ValidContext` (:174) = domain ∧ ∃ r, RoleSide r ∧ OtherArc r (other ≠ r, other ≠ mate r at T_{w+3});
  `ValidContext.E_history` (:229) adds the connectivity of start to ⟨cell, r⟩ in T_w; value eValue = 0 / 1.
  `E_bit` (:243): the decision bit is 0 in BOTH kinds, so the bit does not identify the label.
- `E_recognised` (:287) needs RealisesArcs R blank w, a rotor oracle o with RotorOracleCorrect blank hb w R o, a
  valid context, an entry half-edge e at the cell, e ≠ normalise R o start, and (T_w).CurveConnected start e. It
  yields a role side on the traced curve IN THAT ONE HISTORY. For both histories each premise is needed at u and
  at v.
- To force the disputed equality through E one needs, with ⟨·, b⟩ on K: an E instance in history u AND one in
  history v with the SAME kind (0 = 0 or 1 = 1). Same cell or same role side is not needed: distinct cells or
  sides of one kind would do. Kinds 7 at one return and 11 at the other give 0 and 1: no contradiction.

## 5 Which premises transfer (NP, mine)
(P7) Every node-7 role side is off K, in both histories, for every cell and every ρ. A role side has
OnGamma σ_{w+3} ⟨y, a⟩; for w = u this gives δ⟨y, a⟩ = 0 by labelDifference_zero_on_gamma at k = 3 ≤ ρ; for w = v
first σ_{v+3} = toggleOn σ_{u+3} M (field_shadow_upto, k = 3 ≤ ρ) and onGamma_toggleOn. δ = 1 on K. So the
connectivity premise of node7_E_history is false for every b with ⟨y, b⟩ on K. No domain membership and no mask
hypothesis is used: it holds for every half-edge of Γ_{u+3}. EVERY E ANCHOR OF KIND 7 IS EXCLUDED FROM K.
(P11, ρ ≥ 4) Every node-11 role side is off K, in both histories. For 3 < ρ the lap-(u+3) and lap-(v+3)
companions are the same half-edge sets (onCompanion_toggleOn with zero_below at 3). For p on one: F1
(`companion_history_label`, MaskArcs.lean:81, private; = (L) of B3) at u+3 and at v+3 gives h_{u+3} p =
natParity (u+4) = natParity (v+4) = h_{v+3} p, so labelDifference (u+3) (v+3) p = 0, and by labelDifference_shift
(3 ≤ ρ+1) δ p = 0. This is F2's first conclusion WITHOUT the mask hypothesis (F2 needs M x only for the absolute
label at u and for the other arc). So for ρ ≥ 4 NO E ANCHOR OF EITHER KIND LIES ON K IN EITHER HISTORY.
(P11, ρ = 3) Lap u+3 is the contact lap; companion agreement at offset 3 is not available. But labels decide:
if z ∈ Node11Domain blank w and AttachedArcs blank (w+3) ⟨z, f⟩ with ⟨z, f⟩ on K, then h_w(K) = 1
(`node11_role_history`, DecisionAnchor.lean:84, and constancy on the T_w curve). δ = 1 on K, so h_u(K) ≠ h_v(K):
a node-11 role side lies on K in AT MOST ONE of the two histories (the one with label 1). In the other history
(label 0) K carries no E anchor of either kind. So at ρ = 3: no common fossil side on K, no pair of distinct
fossil sides or sites on K in the two histories, no recognition of E in both. The joint exclusion USES δ(K) = 1:
it is the contradiction itself read backwards, not independent information.
   Stronger, without domains (NP): half-edges of K are off Γ_{u+m} for every m ≤ ρ (P7's argument), so
   h_{w+3} = h_w on K (`historyParity_blank_const_off_gamma`, Bounds.lean:69). In the label-0 history no half-edge
   of K is on any lap-(w+3) companion (F1 would give 1). In the label-1 history w: the contact cell x is exchanged
   by lap w+3 (`node7_exchange_history`, DecisionDomains.lean:296), so AttachedAt σ_{w+3} x b and ⟨x, b⟩ itself is a
   fossil half-edge of lap w+3 — the fossil side on K exists there; x itself is on Γ_{w+3}, hence not in Π_{w+2}.
   (With one-way persistence — every cell of K is untouched by laps w, w+1, w+2, because a cell of Γ_{u+m}, m < ρ,
   with a side on K would be a mask cell with nonzero count — K is itself the lap-(w+3) fossil through x's other
   arc, and its cells off Γ_{w+3} are node-11 cells of history w whose fossil arc is on K. This uses persistence
   to T_{w+3}, derived here from the collision hypotheses, NOT from base-tiling equality. An E anchor there needs
   K to pass a cell twice; its value is 1, consistent.)

## 6 An arbitrary decision cell z on K
- Both arcs of z on K ⟹ δ = 1 on both ⟹ z ∉ M. F2 does not apply to z; (P7), (P11) do (no mask hypothesis).
- z ∈ Node7Domain w is impossible then: count 1 at w+3 puts one arc on Γ_{w+3} (δ = 0).
- z ∈ Node11Domain w then: impossible for ρ ≥ 4 (its fossil arc has δ = 0); for ρ = 3 possible only in the label-1
  history.
- One arc of z on K (mere incidence): the role arc is the other one, δ = 0 there, so z ∈ M: z is a witness of F3
  of the same kind as in section 2; the node formulas give its decision bit = bitOf(h_w(K)), different in the two
  histories — the known terminal failure, nothing new.
- The base data force no cell with both arcs on K, no valid E context on K in both histories and no second
  encounter of the traced curve with the decision cell: with start ⟨x, b⟩, an entry at x other than the normalised
  start would lie on the role arc (`entry_other_arc`), which is off K. I found no implication from N, the rotors
  or the record to any of these.

## 7 Verdict by case
- ρ = 3: NO EXCLUSION of a terminal pair. Anchor exclusions: every node-7 E anchor (both histories, every cell);
  node-11 E anchors on K exist in at most one history. First unsupported implication unchanged:
  BlankReturnDataEq u v ⟹ h_u⟨x, b⟩ = h_v⟨x, b⟩. New: the E route cannot supply it — its premises in both
  histories with one kind are refuted by the hypotheses themselves.
- ρ = 4 and ρ ≥ 5: NO EXCLUSION. No E anchor of either kind on K in either history (stronger than the corrected
  B5/B7, which left the route "not shown closed"). K is free of every recognised anchor — (B1)–(B3), (C), (E) — at
  both returns. For ρ ≥ 5 the contact-cell distinction of B6 is unchanged (odd ρ: witness not a contact cell;
  even ρ ≥ 6: open).
- Overall: INCONCLUSIVE, with the missing implication above. What a successful E argument would exclude: exactly
  the terminal pairs whose K carries valid E anchors of one kind in both histories — a family the audit shows
  empty, for the reason that is the contradiction itself. No terminal family is excluded. Whether a collision
  exists stays open.
- Circularity: nothing assumes injectivity or determination; the unequal successor data are never used as equal;
  (P11, ρ = 3) is flagged as using δ(K) = 1.
- A freely labelled configuration (one T_u curve K avoiding the zero-field cells, δ = 1 on it, label λ on K in one
  history and λ + 1 in the other) satisfies every constraint examined here; its reachability from blank is not
  established and not excluded.

## 8 Candidate lemmas (paper only)
- G1 `labelDifference_zero_on_companion`: odd u, v; BlankReturnDataEq u v; FirstSinglePass u v ρ; k < ρ;
  OnCompanion (lapIter (u + k) Parity.blank) p ⟹ labelDifference u v p = 0. (F2's first conclusion for any p.)
- G2 role sides off the support: with δ q = 1 and (tiling (lapIter u Parity.blank)).CurveConnected q p:
  ¬ OnGamma (lapIter (u + 3) Parity.blank) p; and, for 4 ≤ ρ, ¬ OnCompanion (lapIter (u + 3) Parity.blank) p; the
  same with v in place of u in the two predicates.
- G3 (ρ = 3 exclusivity): not both of — a node-11 role side of history u on K, a node-11 role side of history v
  on K.
