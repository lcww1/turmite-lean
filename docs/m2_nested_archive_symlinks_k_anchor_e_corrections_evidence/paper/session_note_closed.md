# The session's own source notes for the five corrections — CLOSED until the subagent's correction note is frozen

Written by the orchestrating session (Claude Fable 5.2) on 2026-12-02 from its own reading of the Lean sources at the
base commit c03ea00f (statements displayed today at the lines given; proofs read only where said). Source reading
and symbolic reasoning only; nothing evaluated. KT = an inherited kernel-checked theorem whose STATEMENT I read. NP =
a paper deduction of mine, not kernel-checked. (H), x, s, b, K, δ, M, T_r, h_r as in the previous report's B0 to B2.
The previous report is the file at c03ea00f (its fourth version); I held its first version in full and the changed
lines of the later versions; section line numbers are to be taken from the file by whoever cites them.

## C1 — B5/B10, common data (the previous text: "not established" whether one record and one oracle serve both returns)
KT `commonPackage_of_blankReturnDataEq` (TurmiteLean/Parity/ReturnDataBridge.lean:115-121): for all i j,
`BlankReturnDataEq i j →` there exist `R : StoredArcState`, `o : {c : Cell // ¬ R.Material c} → Rotor` and
`ov : {u : Cell // ¬ R.erase.NDom u} → Bool` with `RealisesArcs R blank i ∧ RotorOracleCorrect blank
blank_blockAligned i R o ∧ VisOracleCorrect blank blank_blockAligned i R.erase ov ∧ RealisesArcs R blank j ∧
RotorOracleCorrect blank blank_blockAligned j R o ∧ VisOracleCorrect blank blank_blockAligned j R.erase ov`. No
oddness, no order. Domains: the rotor oracle on the cells that are NOT material in R; the visitedness oracle on the
cells outside the N-domain of the erased record. (Docstring, lines 33-40: the witnesses are the semantic projection
of the return i and the actual oracles at i; they read actual history and are witnesses inside the proof, not
implementations from stored data.)
What it discharges in `E_recognised` (TurmiteLean/Parity/DecisionAnchor.lean:287-293): with σ₀ = blank and
hb = blank_blockAligned, at i = u and at i = v, the premises `hR : RealisesArcs R σ₀ i` and
`ho : RotorOracleCorrect σ₀ hb i R o` — with ONE R and ONE o. `ov` is not a premise of E_recognised. Still needed,
per return: `hv : ValidContext σ₀ i ctx`; an `e` with `TruchetOrientation.isEntry e = true`, `e.cell = ctx.cell`,
`hne : e ≠ normalise R o ctx.start`, and `hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start e` (BASE tiling).
With one R and one o, and T_u = T_v, `normalise R o ctx.start` is one half-edge and hconn is one statement for both
returns (KT `normalise_eq_arcEntry`, DecisionAnchor.lean:273-276, gives it as the entry of the start's arc in the
tiling of the return; the tilings agree). So the previous B5 sentence "which is not established" and the B10 item
are wrong: it IS established, by this KT. Only base-return equalities are used.

## C2 — B4/B5, the valid context at x (the previous text never exhibited it)
Definitions (DecisionAnchor.lean): `structure DecisionContext` with fields `kind`, `cell`, `other` (148-151);
`start = ⟨ctx.cell, ctx.other⟩` (154); `Domain` = Node7Domain / Node11Domain σ₀ i ctx.cell (157-160); `RoleSide σ₀ i
ctx r` = `OnGamma (lapIter (i + 3) σ₀) ⟨ctx.cell, r⟩` (node7) / `AttachedArcs σ₀ (i + 3) ⟨ctx.cell, r⟩` (node11)
(163-166); `OtherArc σ₀ i ctx r` = `ctx.other ≠ r ∧ ctx.other ≠ (tiling (lapIter (i + 3) σ₀) ctx.cell).mate r`
(169-170) — the tiling of T_{i+3}; `ValidContext σ₀ i ctx` = `ctx.Domain σ₀ i ∧ ∃ r, ctx.RoleSide σ₀ i r ∧
ctx.OtherArc σ₀ i r` (174-175).
NP, ρ = 3: ctx₇ = ⟨.node7, x, b⟩, start ⟨x, b⟩ on K.
- at u: Domain = Node7Domain blank u x (x a contact cell: count 1 at u + 3; off Γ_{u+2}; off K2_u — the previous
  report's B3). Role side r: a side of x on Γ_{u+3}; s itself serves if s is on that arc (the previous report's
  "s and the role arc are one arc": then OnGamma σ_{u+3} ⟨x, s⟩, the arc being inside Γ_{u+3}); otherwise take the
  Γ side a and note that b is off its arc as well, the cell having two arcs. OtherArc: b ≠ r and b ≠ mate of r in
  T_{u+3} at x; the tile of x is the same in T_u, T_{u+2}, T_{u+3} (x untouched by laps u, u+1, u+2: zero_below for
  k < 3), and b was chosen off the arc of s in T_{u+2}.
- at v: Node7Domain blank v x (same counts and Γ's for offsets ≤ 3 = ρ by the field relation; K2_v = K2_u by
  agreement at offsets 0, 1 < ρ); RoleSide: OnGamma σ_{v+3} = OnGamma σ_{u+3} (field relation at k = 3 ≤ ρ,
  onGamma_toggleOn); OtherArc: T_{v+3} x = T_{u+3} x. So ctx₇ is VALID at u and at v.
NP, ρ ≥ 4: ctx₁₁ = ⟨.node11, x, b⟩.
- at u: Node11Domain blank u x (x a mask cell on a lap-(u+3) companion; off Γ_{u+2}, Γ_{u+3} by zero_below at 2, 3
  < ρ; off K2_u). RoleSide r = s: AttachedArcs blank (u + 3) ⟨x, s⟩ = OnCompanion σ_{u+3} ⟨x, s⟩, by the choice of
  s. OtherArc: b off the arc of s in T_{u+3}, by the choice of b at k = 3.
- at v: Node11Domain blank v x and OnCompanion σ_{v+3} ⟨x, s⟩, both by companion agreement at offset 3 < ρ
  (onCompanion_toggleOn with zero_below) and the field relation; T_{v+3} x = T_{u+3} x. So ctx₁₁ is VALID at u and v.
Why recognition at x still fails (NP): suppose E_recognised's premises at return w ∈ {u, v}: it returns a role
side r′ with `(tiling (lapIter w blank)).CurveConnected ctx.start ⟨x, r′⟩`. The role arc at x carries δ = 0 (node 7:
on Γ_{u+3}, the endpoint k = 3 ≤ ρ of labelDifference_zero_on_gamma; node 11: F2's first conjunct at k = 3 < ρ; any
other role side of the same kind too: Γ_{u+3} resp. a lap-(u+3) companion common to both histories). The start has
δ = 1. δ is constant on T_u curves (AdmissibleChange.constant_on_connected with labelDifference_admissible) and
T_v = T_u. So the conclusion is false; the premises cannot all hold; hR, ho (C1) and hv (above) do; an entry e at x
with he and hcell other than the normalised start exists as a half-edge (the entry of the role arc), so the premise
that fails is hconn: that entry is not on K. Validity is NOT what fails. Scope: this is about the cell x. For
another decision cell z on K the previous case verdict stands unchanged (node 7 and, for ρ ≥ 4, node 11 role sides
carry δ = 0; at ρ = 3 node 11 on K in at most the label-1 history).

## C3 — B9/B10, reflection and CL3 (the previous text: reflection symmetry "not examined"; CL3 a candidate lemma)
`labelDifference i j = fun q => historyParity Parity.blank blank_blockAligned i q + historyParity Parity.blank
blank_blockAligned j q` (TurmiteLean/Highways/PlateauSeparation/Shadow.lean:51-52), "written exactly as in
blank_returns_classification" (its docstring, 49-50). KT `blank_returns_classification`
(TurmiteLean/Parity/ReflectionReturns.lean:162-177): for odd i, j with the three equalities hV, hrot, hrec (= the
three conjuncts of BlankReturnDataEq i j, through `blankReturnDataEq_iff`, as Shadow.lean:61-62 uses them), five
conjuncts; the third: `∀ q, h_i (reflectHalfEdge q) + h_j (reflectHalfEdge q) = h_i q + h_j q`, i.e.
δ (reflectHalfEdge q) = δ q; the fourth: `∀ q, MeetsLine (tiling (lapIter i blank)) q → h_i q + h_j q = 0`, i.e.
MeetsLine in the base tiling ⟹ δ q = 0. So: reflection invariance of δ is KT, not open; CL3 (δ q = 1 ⟹ the curve
through q misses the mirror line) is the contrapositive of the fourth conjunct — an immediate corollary of a KT, no
new proof obligation; "the curve through q" is `MeetsLine T q` = ∃ q′ connected to q on the line
(AxisIncidence.lean:48-49; independent of the representative, `meetsLine_iff_of_connected`, :52). The previous
report's derivation of the mirror-line statement through `blank_axis_zero` at both returns re-derived this theorem
(its proof, ReflectionReturns.lean:115-132, is that argument with the origin component treated apart).

## C4 — B3/B7, the witness at ρ = 4
Established: every contact cell (SinglePass u v 4) is a mask cell in Node11Domain blank u (the previous B3). NOT
established: the converse, and equally NOT established that a non-contact witness exists. Node11Domain
(DecisionDomains.lean:193) has no clause about a pass at u + 4; that absence gives no reachable witness that is not
a contact cell. The previous wording "a witness need not be a contact cell, since the node-11 domain asks no pass at
u + 4" reads as an existence claim and is to be replaced by "the converse is unproved". F3's existential witness is
not the selected x unless the premises identify them: they do not (ρ = 4: x is chosen as the second alternative's
cell of terminal_alternatives or as a contact cell; F3's witness is some mask cell of a domain).

## C5 — B8, the history swap (the previous text: "By the u ↔ v symmetry, deriving a one-history value of h on K
would give (E_K).")
Too strong as written. To get h_u(K) = h_v(K) from a derivation of "h_u(K) = c" one needs the SAME derivation in the
orientation (v, u), applied to the SAME half-edge ⟨x, b⟩ (same x, same b, hence the same K) and forcing the SAME
value c. (H) contains u < v; it is used only for the existence of ρ, but FirstSinglePass v u ρ, the mask, the
witness and the sides must be shown to coincide for the swapped pair, and a derivation that uses a history-specific
fact does not transfer. Example at ρ = 3: in the history w that exchanges x at lap w + 3, K carries the label 1
(node7_exchange_history; the companion attached at x); the other history does not exchange x, the same derivation
does not apply there, and its label on K is 0 — no value 1 there, no (E_K).

## Corrected verdict (to be stated as the commission words it)
Missing implication: (H) ⟹ h_u⟨x, b⟩ = h_v⟨x, b⟩, which would contradict δ⟨x, b⟩ = 1. No terminal pair excluded.
Retained, as conditional paper results: K persists as a curve through offset ρ; node-7 E cannot decide K; node-11 E
on K at ρ = 3 at most in the label-1 history; for ρ ≥ 4 neither base return has a library anchor on K; each curve of
supp δ is anchor-free at its own label-0 return, for ρ ≥ 4 at both base returns. Left for the later review decision:
whether reachability forces an anchor on a support curve at either return. Open: anchor completeness; even ρ ≥ 6.
