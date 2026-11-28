# Proposed replacements in B5 and B7 of `docs/m2_verifier_repair_terminal_contact_report.md` (the orchestrating session's text; to be checked, not yet applied)

Written by the orchestrating session (Claude Fable 5.2) on 2026-11-28 from the commission's section 4 and from its own
reading of `TurmiteLean/Parity/DecisionAnchor.lean` lines 1–131 (the module's description, `node7_role_history`,
`node11_role_history`, `node7_E_history`, `node11_E_history`, `node7_E`, `node11_E`) and of the report's lines 127–129
and 137–139. Each replacement is an exact OLD → NEW pair; OLD must occur exactly once in the report. Nothing outside
B5 and B7 changes. Line numbers of the quotations are from my displays; check each.

Why the old text is wrong (my reading of the commission's section 4): B5 said that K "holds no role arc of a cell in
a domain at both returns". That was argued from the role-arc labels, as for the selected witness. For an ARBITRARY
decision cell the argument needs more than was shown: `node11_has_fossil_arc` gives a fossil side in each history
separately, `node11_role_history` at one side needs that side attached in each history, and `node11_E_history` needs
the connection to K in each original tiling; at ρ = 3 the companions of the laps u + 3 and v + 3 are not known to
agree (B4 says so). So the audit has not excluded an anchor E on K; it has only not derived one that is shared by
both histories. B7 repeated the blanket claim ("K passes no anchor cell at u") and called the route closed.

## Replacement 1 (B5, in the paragraph "Nothing carries the bit back to R_u")

OLD:
K passes no anchor cell at u (section B2), and anchor (E) needs `the traced curve K contains BOTH arcs of the cell`[M2:TurmiteLean/Parity/DecisionAnchor.lean:7], but K holds no role arc of a cell in a domain at both returns, and a domain at one return fixes no value by the data. The node formulas reach back only to h_u(K), which is not part of `def BlankReturnDataEq (i j : Nat) : Prop :=`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:57]: **no separate actual-history contradiction** (NP, both).

NEW:
K passes no cell of Γ_u, Γ_{u+1}, Π_u or the unvisited set, so anchors (B1)–(B3) and (C) do not apply to K at u (section B2). Anchor (E) is of another kind: it needs `the traced curve K contains BOTH arcs of the cell`[M2:TurmiteLean/Parity/DecisionAnchor.lean:7] at a decision cell. The selected witness x is no such cell: its role arc carries δ = 0 (B2, B3) and K carries δ = 1. For an arbitrary decision cell the audit derives less. At a cell z in Node11Domain at u and at v, KT `theorem node11_has_fossil_arc`[M2:TurmiteLean/Parity/DecisionDomains.lean:321] gives a fossil side in each history separately; KT node11_role_history at one specified side f needs `(hf : AttachedArcs σ₀ (i + 3) ⟨z, f⟩)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:85] at that half-edge in each history; and KT node11_E_history needs in addition `(hfb : (tiling (lapIter i σ₀)).CurveConnected ⟨z, b⟩ ⟨z, f⟩)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:104], the connection of that arc to K, in each original tiling. At ρ = 3 the lap-(u + 3) and lap-(v + 3) companions are not known to agree (B4). **The audit derives no shared anchor E that forces h_u(K) = h_v(K) from the equal base records.** The node formulas reach back only to h_u(K), which is not part of `def BlankReturnDataEq (i j : Nat) : Prop :=`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:57]: the audit derives no separate actual-history contradiction (NP; the two sentences on anchor (E) were corrected in the milestone m2_audit_names_guard_identity_anchor_e, after the author's review).

## Replacement 2 (B7, first paragraph)

OLD:
It is not established: K passes no anchor cell at u (`These are sufficiency results: a curve without a recognised anchor is simply not decided here.`[M2:TurmiteLean/Parity/Anchors.lean:28-29]), and the label is anchored only from u + 2, through the record whose equality terminality denies.

NEW:
It is not established: admissibility excludes anchors (B1)–(B3) and (C) on K at u (section B2); the audit derives no shared anchor E that forces h_u(K) = h_v(K) from the equal base records (B5); and `These are sufficiency results: a curve without a recognised anchor is simply not decided here.`[M2:TurmiteLean/Parity/Anchors.lean:28-29] The label is anchored at u + 2 (B5), through the record whose equality terminality denies.

## Replacement 3 (B7, the last sentence of the paragraph "Tests")

OLD:
The most promising route, an anchor on K at u, is closed: anchors (B1)–(B3) and (C) need a cell of Γ_u, Γ_{u+1}, Π_u or an unvisited cell on K, which admissibility forbids; (E) needs a role arc on K.

NEW:
The most promising route is an anchor on K at u. Anchors (B1)–(B3) and (C) need a cell of Γ_u, Γ_{u+1}, Π_u or an unvisited cell on K, which admissibility forbids. Anchor (E) needs a decision cell with both of its arcs on K and its premises met in both histories (B5): the audit derives no shared anchor E that forces h_u(K) = h_v(K) from the equal base records, and it does not show that route closed (corrected in the milestone m2_audit_names_guard_identity_anchor_e).

## What stays (the commission: "Keep …")
The record discrepancy at u + 2 (B5, the sentence on anchors (B2) and (B3) at u + 2); the exclusions for anchors
(B1)–(B3) and (C) from admissibility; BlankReturnDataEq u v ⟹ h_u(K) = h_v(K) as the first unsupported implication;
the verdicts of B8, inconclusive for ρ = 3, ρ = 4 and ρ ≥ 5. Nothing in B8, B9, the Summary or Part C is edited.
