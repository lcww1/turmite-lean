# Statement audit (step 3) — milestone m6-stage13-zero-forcing, agent's second reading

Written by the implementing agent (Claude Opus 5.5 subagent) BEFORE any Lean text of the milestone was written (the
only Lean file compiled before it is the `#check` signature probe A/probe_signatures.lean, round R01). Inputs, read in
full: `OPEN/commission_s13zf.txt` (sha256 a8643ba5…), `OPEN/statements_s13zf.md` (sha256 4f105a96…). The fixed texts were
written by the orchestrating session; this audit is the second, independent reading of them against the commission.

## How the comparison was made

1. Every sentence of the commission's §§4–7 (lines 64–195 of the commission file) was read against the 43 fixed blocks
   ([D1]–[D6], [S1]–[S37]), and every fixed block against the commission, by reading.
2. For the twelve formulas that the commission writes out in Lean-like text (§4 lines 77–80; §5 lines 112, 115–117,
   120–122, 135–137; §6 lines 165, 168, 171–173) a script (`A/audit_compare.py`, output `A/audit_compare_output.txt`,
   it opened exactly the two input files) normalised both sides to one token language (σ ↦ `lapIter 13 blank`,
   V ↦ `visitedIter 13 blank emptyVisited`, δ ↦ `stage13Change`, p ↦ `stage13Candidate`; binder type ascriptions
   and parentheses around single tokens dropped) and compared them: 12 pairs, 0 unequal. The binder TYPES that the
   normalisation drops were compared by reading: where the commission gives them (§5 lines 135–137, `(u : Int)
   (L : Nat)` and `(L : Int)`) they are identical; where it does not (the run equations, `∀ L j y₀`), the fixed texts
   use `(L : Nat) (j y₀ : Int)` / `(L : Nat) (x₀ y : Int)`, the only types `MaximalColumnRun` (VisitFluxRuns.lean:178),
   `MaximalRowRun` (VisitFluxRuns.lean:183) and `columnChangeParity` (ChangeParityCount.lean:62) accept, in the
   commission's binder order.
3. The definitions [D2]–[D5] are prose in the commission (§6 lines 147–160) and were compared by reading.

## Requirement → fixed statement(s)

| Commission (line) | Requirement | Fixed statement(s) | Agreement |
|---|---|---|---|
| §4 66–72 | σ, V, p written out; δ := pairChange σ p; σ′ := changedField σ δ | [D1] `stage13Change`, [D6] `stage13Alternative`; σ, V, p are written in full in every text | exact (thin wrappers for δ and σ′ only) |
| §4 74 | raw `reflectHalfEdge`, never `reflectEntry` | every text that reflects uses `reflectHalfEdge`; no text names `reflectEntry` | exact |
| §4 77 | δ p = 1, hence δ ≠ (fun _ => 0) | [S4], [S5] | exact (script: equal) |
| §4 78 | AdmissibleChange σ V δ | [S6] | exact (script: equal) |
| §4 79 | ∀ q, δ (reflectHalfEdge q) = δ q | [S7] | exact (script: equal) |
| §4 80 | ∀ q, MeetsLine (tiling σ) q → δ q = 0 | [S8] | exact (script: equal) |
| §4 76 | "without additional hypotheses in the final stage-13 statements" | [S1]–[S37] | no statement has a premise beyond its own bound variables |
| §4 82 | these three conditions define C | [D2] `C13` = the conjunction of the forms of [S6], [S7], [S8]; [S24] | exact |
| §4 84 | derive reflection invariance, certificate and distinctness; not as assumptions | [S1] (σ), [S2] (V), [S3] (distinctness); the certificate enters as the reviewed term `stageCertificate blank blank_blockAligned 13`, named in [S37] | statements carry the derived facts; the certificate is a reviewed term, not a statement (no fixed statement is needed for it) |
| §5 104 | the component and its mirror are distinct and share no cell | [S3] (distinct), [S10] (no common cell) | exact |
| §5 105 | every supporting cell is odd | [S11] (a cell with a side on which δ is 1 has an odd symbol) | exact, with "supporting" read as "δ is 1 on one of its sides"; [S9] makes that set the cells of K ∪ ςK |
| §5 106 | each supporting cell carries exactly one arc of the pair | [S12] (cells of K: exactly one arc on K), [S13] (cells of ςK: exactly one arc on ςK), together with [S10] (no cell carries half-edges of both); in label form [S14], [S16] | carried jointly; no single statement says "exactly one arc of K ∪ ςK" — remark, not a defect: [S10] excludes the mixed case |
| §5 107 | δ is 1 on exactly one entry side at such a cell, zero on both entry sides elsewhere | [S16], [S17] | exact |
| §5 109 | derive the one-arc property (cell equation, label constancy, all-oddness, separation); address the both-arcs case explicitly | [S12]–[S14], [S16] state it without premise; [S14] states the both-arcs exclusion | the method is a proof obligation (module 1), not a statement |
| §5 111 | reflection preservation of the corner predicate for the actual V | [S18] (one direction; reflectCell is an involution) | exact |
| §5 111 | transport the component's corner avoidance to its mirror | no separate fixed statement: a step of the proof of [S19] (to be a module-1 lemma) | proof obligation |
| §5 112 | ∀ x, IsCornerCell V x → ∀ s, δ ⟨x, s⟩ = 0 | [S19] | exact (script: equal) |
| §5 115–117 | column runs, ∀ L j y₀ | [S20] | exact (script: equal; types as in step 2 above) |
| §5 120–122 | row runs, ∀ L x₀ y | [S21] | exact (script: equal) |
| §5 124–132 | machinery; boundary zeros from admissibility; signed vs modular kept apart; every maximal run, arbitrary coordinates, L = 0 | [S20], [S21] quantify over every L : Nat (0 included) and every j y₀ / x₀ y : Int | statements exact; the rest are proof obligations |
| §5 134–137 | stronger half-column form | [S22] | exact (script: equal; binder types identical) |
| §5 139 | lower zero via axisHalfEdge and the line lemmas, upper zero from admissibility | — | proof obligation |
| §5 141 | state the registered consequence for even u ≠ 0; keep it apart from the stronger form | [S23] (`u % 2 = 0 → u ≠ 0 → …`), [D4] `HC13`; [S22] separate | exact |
| §6 147–150 | C13 | [D2] | exact (prose compared) |
| §6 152–153 | Z13: all maximal column- and row-run parity equations | [D3] (the conjunction of the bodies of [S20], [S21] at ε) | exact |
| §6 155–157 | HC13: every even nonzero u, every L with V(u, L) = false | [D4] (evenness `u % 2 = 0` on Int; nonzero `u ≠ 0`) | exact |
| §6 159–160 | Cor13 | [D5] | exact |
| §6 162 | no reachability, return-difference, finite-support or witness-specific restriction in C13 | [D2] has none | exact |
| §6 164–165 | bundled counterexample | [S28]; components also stated alone as [S24]–[S27] | exact (script: equal) |
| §6 167–173 | the two negations | [S29], [S30] | exact (script: equal) |
| §6 175 | quantifiers and domains preserved; no unproved premise | [S28]–[S30] | exact |
| §7 181–187 | σ′ ≠ σ; ReflInvariant σ′; rotor fields and tilings; full stage record; certificate with the same V and origin label; labels C.τ + δ, flipping at p and ςp | [S31]; [S32]; [S33] (pointwise ∀ x, the reviewed form; equal to function equality by funext), [S34]; [S35]; [S37] | exact |
| §7 189 | stageCertificate and the reviewed origin-label theorem; derive the label convention | [S36] `originIter 13 0 = 1`; [S37] names `originIter 13 0` and `stageCertificate blank blank_blockAligned 13` | exact |
| §7 191–195 | no claim about another trajectory's visited history, reachability, a later stage, a second return or an M6 query | no fixed statement makes such a claim | exact |
| §2 31–38 | the objective's six items and the two refutations | [S24], [S25], [S26], [S27], [S31]–[S35] with [S37], [S29], [S30] | exact |

## Fixed statement → commission sentence

[D1] §4 line 71. [S1], [S2] §4 line 84 ("reflection invariance"). [S3] §4 line 84 ("distinctness of the two
components") and §5 line 104. [S4], [S5] §4 line 77. [S6] §4 line 78. [S7] §4 line 79. [S8] §4 line 80. [S9] added by
the orchestrating session: the support of δ is exactly K ∪ ςK, which makes "supporting cell" of §5 lines 105–107
precise. [S10] §5 line 104. [S11] §5 line 105. [S12], [S13] §5 line 106. [S14] §5 line 109 ("Address the cancelling
both-arcs case explicitly"). [S15] added by the orchestrating session: the toggle mask of δ is the set of supporting
cells, the step by which the count Q_H of §5 line 128 becomes the number of supporting cells in a run (item 4 of the
earlier occurrence report, §2). [S16], [S17] §5 line 107. [S18] §5 line 111. [S19] §5 line 112. [S20] §5 lines
115–117. [S21] §5 lines 120–122. [S22] §5 lines 135–137. [S23] §5 line 141. [D2]–[D5] §6 lines 147–160. [S24]–[S27]
added by the orchestrating session: the four conjuncts of [S28] stated separately. [S28] §6 line 165. [S29] §6 line 168.
[S30] §6 lines 171–173. [D6] §4 line 72. [S31]–[S35], [S37] §7 lines 182–187. [S36] §7 line 189.

## What no fixed statement carries / what a fixed statement adds

- Required by the commission but carried by no fixed statement: none of the commission's STATED results. The
  commission's proof instructions (one-arc derivation, both-arcs case, transport of corner avoidance to the mirror,
  boundary zeros from admissibility and from the line lemmas, signed identity kept apart from its reduction modulo
  2) are obligations on the proofs; they are not, and need not be, separate statements.
- Beyond the commission: [S9], [S15] (two characterisations, both consequences of the commission's objects; no new
  object, no scope beyond §§4–7) and [S24]–[S27] (components of [S28]). No fixed statement asserts reachability, an
  actual return, a later stage, a second trajectory's history, an M6 query or anything about stage 14 or 15.

## Result

No fixed statement or definition was found wrong, false as far as can be judged before proving, missing, or claiming
more than the commission. Quantifiers, domains, binder order and hypotheses agree exactly for every formula the
commission writes out. Remarks (not defects): "exactly one arc of the pair" is carried by [S12]+[S13]+[S10] (and in
label form by [S14], [S16]); the transport of corner avoidance to the mirror is a step of [S19]'s proof; [S33] is the
pointwise form of rotor-field equality. Implementation may proceed (brief step 4).
