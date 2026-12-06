# Session note (orchestrator) — the equality case v = u + ρ + 2 and the two replacement passages

Written by the orchestrating session from the sources, before any text of the subagent on these parts exists (the
subagent's Phase 1 is the Lean module only). A working note: NOT for placement. Line numbers are those of the
baseline 487ffcd1. Status marks: KT = a Lean declaration whose statement I read (not re-checked by me here); KC = the
new theorem of this milestone, once the pinned Lean has checked it; EP = an earlier report's paper deduction; NP = a
paper deduction made here. Nothing here is compiled or evaluated.

Notation: σ_k = lapIter k Parity.blank, T_k = tiling σ_k, Γ_k its origin curve (OnGamma σ_k), δ = labelDifference u v,
M = returnMask u v, r = u + ρ, q★ = ⟨c★, south⟩, C★ = the T_u component of q★.

## A. The corollary

Hypotheses: odd u < v, BlankReturnDataEq u v, FirstSinglePass u v ρ, and v = r + 2 = u + ρ + 2; c★ the top-right
cell of F (the witness of topRight_cell_ne_first_contact). Paper premise (EP): δ(q★) = 1.

Conclusion: ∃ y b, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ δ⟨y, b⟩ = 1 ∧ T_u.CurveConnected q★ ⟨y, b⟩.

A0 (EP, not re-derived). δ(q★) = 1. Corrections note §1: step 2, c★ ∈ M (line 25: "EP: M6, C3, line 187; EP, audit,
line 36"); step 3, the support arc of c★ is its south–west arc (line 26: "EP, audit, line 37"); step 4 fixes q★ on
that arc with δ q★ = 1 (line 27). The top-right-cell report §5 keeps both at paper status (lines 202, 204). No Lean
declaration states either. Everything below that uses δ(q★) = 1 is conditional on this paper premise.

A1 (NP from KT). A lap j with r < j < v and q★ on Γ_j. If q★ were off Γ_{u+m} for every m < v − u,
historyParity_blank_const_off_gamma (Bounds.lean:69) at i = u, n = v − u would give h_v(q★) = h_u(q★), so
δ(q★) = h_u + h_v = 0 (parity_double), against A0. So some m < v − u has q★ on Γ_{u+m};
labelDifference_zero_on_gamma (Bounds.lean:93) gives δ = 0 on Γ_{u+k} for k ≤ ρ, so m > ρ. This is the argument of
the private singlePass_later_lap (FirstContact.lean:208–228) run for the fixed half-edge q★ instead of the side
that its line 204 chooses; the Lean lemma itself is about a mask cell's side and does not apply to q★ as stated.
(Parent audit §4, line 59, "The sweep lap".) Only existence and r < j < v are used; the uniqueness of the audit's
line 59 (two private lemmas) is NOT used.

A2 (arithmetic). v = r + 2 leaves only j = r + 1.

A3 (KT + A0). q★ is off Γ_r: Bounds.lean:93 at k = ρ would give δ(q★) = 0.

A4 (KT). σ_{r+1} = lapSymbols σ_r (lapIter_succ', Returns.lean:112), so OnGamma (lapSymbols σ_r) q★;
onGamma_lap_confined (Companions.lean:93–94), IN ITS STATED DIRECTION (from the next origin curve back), gives
OnGamma σ_r q★ ∨ OnCompanion σ_r q★; by A3 the second.

A5 (definitions, Companions.lean:30–35). OnCompanion σ_r q★ = ∃ x w, AttachedAt σ_r x w ∧ T_r.CurveConnected ⟨x, w⟩ q★;
AttachedAt σ_r x w = visitCount σ_r x = 1 ∧ Exchanged σ_r x ∧ ¬ OnGamma σ_r ⟨x, w⟩. Put y := x, b := w: y is passed
once by the lap r, exchanged by it, ⟨y, b⟩ is off Γ_r, and T_r.CurveConnected ⟨y, b⟩ q★ — a connection in T_r, not
yet in T_u.

A6 (NP from KT; the audit's claim A, lines 57 and 67). Tile agreement on the whole of C★ through T_r:
for every q with T_u.CurveConnected q★ q and every k ≤ ρ, T_{u+k} q.cell = T_u q.cell. Induction on k; step k → k + 1
for k < ρ: let x = q.cell. δ(q) = δ(q★) = 1 (AdmissibleChange.constant_on_connected, AdmissibleChange.lean:146, for
the admissible δ at σ_u, Shadow.lean:59–62). If 0 < visitCount σ_{u+k} x, some side g has ⟨x, g⟩ on Γ_{u+k}
(gammaCell_iff, Companions.lean:43), where δ = 0 (Bounds.lean:93, k ≤ ρ); lemma L below gives x ∈ M, and zero_below
(StoppedShadow.lean:97–99, k < ρ) gives visitCount σ_{u+k} x = 0: contradiction. So the count is 0, x is not
exchanged (not_exchanged_of_zero, Lap.lean:176) and keeps its tile (tiling_lap_of_not, Lap.lean:143, with
lapIter_succ'). The induction needs no statement that C★ is a component of T_{u+k}: only the tiles at the cells of
the T_u component.
  Lemma L (NP from KT): a cell x with sides g, g′ such that δ⟨x, g⟩ = 0 and δ⟨x, g′⟩ = 1 is in M. δ is constant on
  the two half-edges of each T_u arc (arc_constant, AdmissibleChange.lean:67); arcEntry (Symbols.lean:87) of a side
  is an entry side (arcEntry_entry, line 100) on the same arc (arcEntry_mem, line 103); so the entry sides of the
  arcs of g and g′ carry 0 and 1, are different, and are the two members of entryPair (entry_iff_pair, line 96);
  changeMask (AdmissibleChange.lean:78–79) is the inequality of δ at those two.

A7 (KT). connected_iff_of_agree (ContactPersistence.lean:47–49) at T = T_u, T′ = T_r, p = q★, premise A6 at k = ρ:
T_r.CurveConnected q★ q ↔ T_u.CurveConnected q★ q for every q. With the symmetry of CurveConnected
(curve_equivalence, TilingConnectivity.lean:18) A5 gives T_u.CurveConnected q★ ⟨y, b⟩.

A8 (KT + A0). δ⟨y, b⟩ = δ(q★) = 1 (constancy on the T_u component, as in A6).

A9 (NP from KT). Mask membership and SinglePass. visitCount σ_r y = 1 gives a side g of y on Γ_r (gammaCell_iff),
with δ⟨y, g⟩ = 0 (Bounds.lean:93, k = ρ): the traversed arc. y is a cell of C★ (A7), so T_r y = T_u y (A6): the arc
of T_r that Γ_r traverses at y is an arc of T_u, δ = 0 on both its half-edges, and b lies on the other arc (it is off
Γ_r by A5 and carries δ = 1 by A8). Lemma L: y ∈ M. With the count 1: SinglePass u v ρ y (Contact.lean:52–53).

A10 (KC, this milestone's theorem, applied on paper). 0 ≤ y.2: if y.2 ≤ −1, T1 at c = c★, s = south, with A8, would
give ¬ T_u.CurveConnected ⟨c★, south⟩ ⟨y, b⟩, against A7.

A11 (KT). Parity. gap_bound_parity (Bounds.lean:143–144): u + ρ + 2 + ρ % 2 ≤ v. With v = u + ρ + 2 this forces
ρ % 2 = 0: equality requires EVEN ρ. (Also directly: v − u is even.) With firstSinglePass_three_le (Contact.lean:168)
an even ρ is ≥ 4, so 4 ≤ ρ need not be assumed separately in the equality case. ρ = 4 gives v = u + 6, which is the
least gap any ordered odd pair with equal data can have (gap_six, Bounds.lean:151). For ODD ρ the bound reads
u + ρ + 3 ≤ v: equality v = u + ρ + 2 does not occur, and the least gap v = u + ρ + 3 is a DIFFERENT case that this
argument does not cover (there A1 leaves j ∈ {r + 1, r + 2}).

What the corollary says and does not say. At EACH admissible pair with v = u + ρ + 2, some first-contact cell in a
row ≥ 0 has a support side on C★ (the audit's statement (C) at that pair; the audit's "conditional connection" with
its hypothesis j₀ = u + ρ + 1 now forced). It is conditional on A0 (paper) and on the pair. It exhibits no pair
reachable from blank and does not show that a pair with v = u + ρ + 2 exists. It does not say WHICH first-contact
cell: sharing for a prescribed upper contact is open. For v > u + ρ + 2 (the general same-side case) nothing is
gained. No base anchor, no terminal-pair exclusion, nothing on c★ = x; terminality is not used.

Extra remarks (mine; check before use). (i) In the equality case y is EXCHANGED by the lap u + ρ (A5): the audit's
case (a), with m₀ = u + ρ. (ii) The y of A5 comes from an existential (OnCompanion): no uniqueness. (iii) A6 does
not use v = u + ρ + 2 or j; it holds at every admissible pair, given A0.

## B. Replacement passage 1 — audit §2, line 29, "a sweep of y's support arc"

Affected clause (parent audit, line 29): "… and gives `u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y`
[…FirstContact.lean:201], a sweep of y's support arc; …".

What is wrong: the STATEMENT of the private singlePass_later_lap (line 201) says only that some later lap has
positive visit count at y. Its PROOF chooses one side s of y with δ⟨y, s⟩ = 1 (line 204: the side parity_eq_one_of_ne
returns) and finds the HALF-EDGE ⟨y, s⟩ on Γ_j (lines 208, 222–224). "y's support arc" is an arc of the base tiling
T_u; the tile of y in T_j may be the other one (y is passed, perhaps exchanged, by laps between u + ρ and j), so in
T_j the side s may be paired with a different side. Nothing read says that Γ_j traverses the T_u arc.

Replacement (draft): "… and gives `u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y`[…:201]: some later
lap has positive visit count at y. That is the lemma's statement (KT, private). Its proof finds the chosen base
support half-edge ⟨y, s⟩, δ⟨y, s⟩ = 1 in T_u, on the origin curve Γ_j (lines 208, 222–224): a statement about that
half-edge, not about an arc — the tiling T_j may pair the side s differently from T_u. For a prescribed side s′ of y
with δ⟨y, s′⟩ = 1 the same argument, run for the fixed half-edge ⟨y, s′⟩ (lines 208–228; NP, since the private lemma
does not export its side), gives a lap j′, u + ρ < j′ < v, with ⟨y, s′⟩ on Γ_{j′}; j′ need not equal j."

Other places in the audit where arc language describes a later lap (to check when the passage is written): §2 line
33 "y's extra departure, on its δ = 0 arc"; §4 line 59 uses half-edge language already (q★ on Γ_{j₀}).

## C. Replacement passage 2 — audit §5, lines 71–75, "equivalently, the lap u + ρ passes a cell of C★"

Affected clauses. Line 71: "from a first-contact cell y with 0 ≤ y.2 and its support arc on C★ (equivalently, the lap
u + ρ passes a cell of C★) to a contradiction …". Line 73: "Given δ(q★) = 1, (S) is equivalent to: no cell carrying
a half-edge of C★ has positive visit count in lapIter (u + ρ) Parity.blank (NP, claim A)." Line 75: "(C) … given
δ(q★) = 1, equivalently some cell carrying a half-edge of C★ has positive visit count in lapIter (u + ρ)
Parity.blank. … the version for every first-contact y fails (S5)."

What is wrong: line 71's parenthesis equates a statement about a NAMED cell y with an existential over the cells of
C★. The equivalence is between two existentials at a fixed pair; for a named y only one direction holds.

The correct statements, for a FIXED admissible pair, given δ(q★) = 1 (EP):
(E) [∃ y, SinglePass u v ρ y ∧ ∃ b, δ⟨y, b⟩ = 1 ∧ T_u.CurveConnected q★ ⟨y, b⟩] ⟺ [∃ z, z carries a half-edge of C★
    ∧ 0 < visitCount σ_{u+ρ} z]. (⟹: z = y, count 1. ⟸: claim A — such a z is in M (lemma L, with a Γ_{u+ρ} side
    where δ = 0), hence SinglePass (mask_positive_iff_singlePass, StoppedShadow.lean:151–153), and its half-edge on
    C★ is a support side connected to q★. NP.)
(N) For a named y: [SinglePass u v ρ y ∧ ∃ b, δ⟨y, b⟩ = 1 ∧ T_u.CurveConnected q★ ⟨y, b⟩] ⟹ the lap u + ρ visits y,
    a cell of C★. The converse for the named y does not follow: a visit of the lap at SOME cell z of C★ makes z a
    sharing first-contact cell and says nothing about y.
(S) and (C) are statements quantified over the cells of one pair: (S) at a pair ⟺ ¬ [∃ z …]; (C) at a pair ⟺ [∃ z …]
    — both by (E). (In (S) the restriction 0 ≤ y.2 costs nothing: by the lower-row separation every cell with a
    half-edge on C★ lies in a row ≥ 0 — S2: C★ does not meet the line and q★ is above it.)
Mirror consequence, conditionally at a given admissible pair: IF (u, v) is an admissible pair, it has a first-contact
cell y (FirstSinglePass), hence the first-contact cell ςy (S4, EP checked), and one of the two lies in a row ≤ −1,
whose support sides are not connected to q★ (KC once T1 is checked): at that pair "every first-contact cell shares
C★" is false. No pair is asserted to exist.

Replacement (draft) — to be written out per line, with the audit's status marks kept: line 71's parenthesis becomes
"(for such a y the lap u + ρ passes a cell of C★, namely y; conversely, a cell of C★ passed by the lap u + ρ is SOME
first-contact cell with a support side on C★ — claim A, given δ(q★) = 1 — not necessarily a named one)"; lines 73 and
75 say "at a fixed admissible pair" and quantify separately.
