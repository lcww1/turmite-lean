# Final replacements in B5 and B7 of `docs/m2_verifier_repair_terminal_contact_report.md`, SECOND VERSION (the orchestrating session's text after the subagent's two readings; four exact OLD → NEW pairs)

Written by the orchestrating session (Claude Fable 5.2) on 2026-11-28 after the subagent's review of the proposed
text (`review_of_proposed_B5_B7.txt`: 2 MATERIAL, 6 WORDING). Decisions: T-1 adopted (pair 1 below is new); T-2
adopted (the provenance parenthesis rewritten; "(NP, both)" kept on the retained clause; "after the author's review"
removed); T-3, T-4, T-5, T-7, T-8 adopted with the proposed wording; T-6: option (i), left as it is (only the
node-11 domain is analysed, as in the commission). Second version, after the subagent's second reading
(`review_of_final_B5_B7.txt`: 1 MATERIAL, 1 WORDING): F-1 adopted (pair 3: "so no anchor result is shown to decide
K"); F-2 adopted (pairs 3 and 4 name the parties). Pairs 1 and 2 are unchanged. Each OLD must occur exactly once in
the report; nothing outside B5 and B7 changes; the report keeps its 171 lines.

## Pair 1 (B5, the first sentence of the paragraph)

OLD:
Nothing carries the bit back to R_u (NP, both; the argument is the subagent's).

NEW:
The audit finds nothing that carries the bit back to R_u (NP, both; the argument is the subagent's; its step on anchor (E) is corrected below).

## Pair 2 (B5, the same paragraph)

OLD:
K passes no anchor cell at u (section B2), and anchor (E) needs `the traced curve K contains BOTH arcs of the cell`[M2:TurmiteLean/Parity/DecisionAnchor.lean:7], but K holds no role arc of a cell in a domain at both returns, and a domain at one return fixes no value by the data. The node formulas reach back only to h_u(K), which is not part of `def BlankReturnDataEq (i j : Nat) : Prop :=`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:57]: **no separate actual-history contradiction** (NP, both).

NEW:
K passes no cell of Γ_u, Γ_{u+1}, Π_u or the unvisited set, so anchors (B1)–(B3) and (C) do not apply to K at u (section B2). Anchor (E) is of another kind: it needs `the traced curve K contains BOTH arcs of the cell`[M2:TurmiteLean/Parity/DecisionAnchor.lean:7] at a decision cell. The selected witness x is no such cell: its role arc carries δ = 0 (B2, B3), K carries δ = 1, and δ is constant along the curves of T_u (B2), so the role arc is not on K. For an arbitrary decision cell the audit derives less. At a cell z in Node11Domain at u and at v, KT `theorem node11_has_fossil_arc`[M2:TurmiteLean/Parity/DecisionDomains.lean:321] gives a fossil side in each history separately; KT node11_role_history at one specified side f needs `(hf : AttachedArcs σ₀ (i + 3) ⟨z, f⟩)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:85] at that half-edge in each history; and KT node11_E_history needs in addition `(hfb : (tiling (lapIter i σ₀)).CurveConnected ⟨z, b⟩ ⟨z, f⟩)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:104] in each original tiling, which, for a side b with ⟨z, b⟩ on K, puts the fossil arc on K as well. At ρ = 3 the lap-(u + 3) and lap-(v + 3) companions are not known to agree (B4), so a side f satisfying hf in both histories is not given. **The audit derives no shared anchor E that forces h_u(K) = h_v(K) from the equal base records** (NP; corrected in the milestone m2_audit_names_guard_identity_anchor_e as the author's commission directs: the session's text, checked by that milestone's subagent). The node formulas reach back only to h_u(K), which is not part of `def BlankReturnDataEq (i j : Nat) : Prop :=`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:57]: the audit derives no separate actual-history contradiction (NP, both).

## Pair 3 (B7, first paragraph)

OLD:
It is not established: K passes no anchor cell at u (`These are sufficiency results: a curve without a recognised anchor is simply not decided here.`[M2:TurmiteLean/Parity/Anchors.lean:28-29]), and the label is anchored only from u + 2, through the record whose equality terminality denies.

NEW:
It is not established: admissibility excludes anchors (B1)–(B3) and (C) on K at u (section B2), and the audit derives no shared anchor E that forces h_u(K) = h_v(K) from the equal base records (B5), so no anchor result is shown to decide K (`These are sufficiency results: a curve without a recognised anchor is simply not decided here.`[M2:TurmiteLean/Parity/Anchors.lean:28-29]). The label is anchored at u + 2 (B5), through the record whose equality terminality denies (the reasons corrected in the milestone m2_audit_names_guard_identity_anchor_e: the session's text, checked by that milestone's subagent).

## Pair 4 (B7, the last sentence of the paragraph "Tests")

OLD:
The most promising route, an anchor on K at u, is closed: anchors (B1)–(B3) and (C) need a cell of Γ_u, Γ_{u+1}, Π_u or an unvisited cell on K, which admissibility forbids; (E) needs a role arc on K.

NEW:
The most promising route is an anchor on K at u. Anchors (B1)–(B3) and (C) need a cell of Γ_u, Γ_{u+1}, Π_u or an unvisited cell on K, which admissibility forbids. To force h_u(K) = h_v(K), anchor (E) would need a decision cell with both of its arcs on K and its premises holding in both histories (B5): the audit derives no shared anchor E that forces h_u(K) = h_v(K) from the equal base records, and it does not show that route closed (corrected in the milestone m2_audit_names_guard_identity_anchor_e: the session's text, checked by that milestone's subagent).

## End of the pairs
