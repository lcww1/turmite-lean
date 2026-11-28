# Orchestrator's own note on the paper question (written before the subagent's paper pass; not shown to it until its blind pass is frozen)

Author: the orchestrating session (Claude Fable 5.2). Written 2026-11-28 while the subagent worked on the verifier
repairs (Phase 1). Sources I read for it: `docs/m2_plateau_first_contact_report.md` lines 5–96;
`docs/m2_plateau_terminal_sliding_report.md` §§3–5 and 8; `TurmiteLean/Parity/Certificate.lean`, `Decision.lean`,
`Companions.lean` (whole files); `AdmissibleChange.lean` lines 1–90; `DecisionDomains.lean` lines 36–340 in parts;
`StageRecord.lean` lines 1–60; `ReturnDataInjectivity.lean` lines 1–60; `ComponentToggle.lean` lines 245–275; the
statement headers (not the proofs) of `Highways/PlateauSeparation/Shadow.lean`, `Highways/PlateauFirstContact/
{Contact,StoppedShadow,Bounds}.lean` and the four `Highways/PlateauTerminalSliding` modules. Nothing was evaluated;
no Lean was run. STATUS WORDS: KT = an inherited kernel-checked theorem (named); EP = an earlier paper deduction
(named report); NEW = a paper deduction of this note, not kernel-checked; OPEN = not derived.

## 0. Setting and notation
u < v odd, D := `BlankReturnDataEq u v`, ρ with `FirstSinglePass u v ρ`, terminal: ¬ `BlankReturnDataEq (u+2) (v+2)`.
σ_r = `lapIter r Parity.blank`, T_r its tiling, Γ_r its origin curve, c_r = `visitCount σ_r`,
h_r = `historyParity Parity.blank blank_blockAligned r`, δ = `labelDifference u v` = h_u + h_v, M = `returnMask u v`.
Comp(r) = the cells of `CompanionCell σ_r`. natParity as in `Transport.lean`. u and v are odd, so the stage u + k
and the stage v + k have the same origin label natParity (u + k) = 1 + natParity k (`originIter_eq`).

Inherited (KT), used below: the shadow for k ≤ ρ (`field_shadow_upto`: σ_{v+k} = toggleOn σ_{u+k} M;
`visitCount_shadow_upto`), `zero_below` (k < ρ: M has count 0 at u + k), `label_shadow_upto` and
`labelDifference_shift` (k ≤ ρ + 1), `labelDifference_zero_on_gamma` (k ≤ ρ), `labelDifference_admissible` (δ is an
`AdmissibleChange` of the stage u: zero on EVERY half-edge of every cell of Γ_u, Γ_{u+1} and Comp(u+1), constant on
the arcs of T_u), `original_mask_avoids_K2`, `two_step_slide_iff`, `terminal_alternatives`, `shifted_pi_ne`,
`mask_companion_in_piDom`, `pi_witness`, `F1_witness`, `F0_witness`, `exchange_decisions_opposite`,
`contact_cell_on_companion`, `gamma_lap_arc_on_companion`, `onCompanion_toggleOn`, `tiling_toggleOn`,
`Certificate.companion_label`, `Certificate.fossil_label`, `Certificate.constant_on_connected`,
`stageCertificate`, `stageCertificate_eq_history`, `historyParity_blank_const_off_gamma`, and — the decisive ones —
`Node7Domain`, `Node11Domain`, `node7_history_blank`, `node7_exchange_history`, `node11_history_blank`,
`untouched_of_not_K2` (`DecisionDomains.lean`).

## 1. The role label of an attached component (NEW, but an immediate corollary of KT; no collision needed)
(L) For every r and every half-edge p with `OnCompanion σ_r p`: h_r p = natParity (r + 1).
Proof. `stageCertificate blank _ r` is a certificate of (σ_r, V_r) with origin label natParity r and labels h_r
(`stageCertificate_eq_history`). Unpack `OnCompanion`: a site y, a side w with `AttachedAt σ_r y w` (c_r y = 1,
`Exchanged σ_r y`, ⟨y,w⟩ off Γ_r) and T_r-connectivity ⟨y,w⟩ ~ p. If r is odd the origin label is 1 and
`companion_label` gives h_r ⟨y,w⟩ = 0; if r is even it is 0 and `fossil_label` gives 1; `constant_on_connected`
carries the value to p. In both cases the value is natParity (r + 1), the origin label of the NEXT stage. ∎
The tiling in which the half-edges are connected is T_r, the tiling of the attaching lap — not T_u.

## 2. Under a collision: every component attached below ρ is common to both histories and carries δ = 0 (NEW)
(C) For k < ρ: `OnCompanion σ_{v+k}` = `OnCompanion σ_{u+k}` (`onCompanion_toggleOn` with `zero_below` and the
shadow), and for every p on such a component δ p = 0: by (L) at r = u + k and r = v + k (same parity) the two actual
labels agree, and δ = `labelDifference (u+k) (v+k)` (`labelDifference_shift`).
Consequences for a mask cell x and k < ρ with `CompanionCell σ_{u+k} x`, say `OnCompanion σ_{u+k} ⟨x,s⟩` with site y:
 (a) y ≠ x and y ∉ M: c_{u+k} y = 1, while every mask cell has count 0 at u + k (`zero_below`).
 (b) ⟨x,s⟩ is not on Γ_{u+k} (x has count 0 there): the companion arc is not an origin-curve arc at that stage.
 (c) s lies on the δ = 0 arc of x; the other arc of x carries δ = 1 (M x says the two arcs carry different changes:
     `changeMask`, with `AdmissibleChange.arc_constant`; x keeps its tile through the laps u, …, u + k − 1,
     being untouched). So the companion occupies the arc on which the histories AGREE; membership of the cell alone
     does not select the δ = 1 arc, and here it is the other one.
 (d) the actual labels at the ORIGINAL return: h_u ⟨x,s⟩ = h_v ⟨x,s⟩ = natParity k
     (`historyParity_blank_const_off_gamma` from u to u + k, x being untouched; then (L): natParity (u + k + 1) =
     natParity k as u is odd). On the other arc: h_u = λ, h_v = λ + 1 for some λ (no value is forced).
 (e) a companion of a lap below ρ meets no cell with BOTH arcs in supp δ, and meets a mask cell only once.
No persistence of a component between two stages is used: connectivity is used only inside T_{u+k}, for the two
certificates of the stages u + k and v + k, which share that tiling; the transport in time is at the single cell x.

## 3. The class of a mask cell, and a selection rule (NEW)
For x in M let a0(x) be its δ = 0 arc and cl(x) := h_u on a0(x) (= h_v there). Then, for k < ρ:
   x ∈ Comp(u + k)  ⟹  cl(x) = natParity k,
and for a first-contact cell x (`SinglePass u v ρ x`; its Γ_{u+ρ} arc is a0(x) by `labelDifference_zero_on_gamma`,
with label natParity (u + ρ), unchanged since u):   cl(x) = natParity (ρ + 1).
So: class-0 cells can meet components attached below ρ only at EVEN offsets (odd laps, companion label 0), class-1
cells only at ODD offsets (even laps, fossil label 1). `original_mask_avoids_K2` (offset 1) therefore constrains
class-1 cells only; the slide criterion at offset 3 likewise. For a terminal pair: if ρ = 3 the contact cells are
class 0; if ρ ≥ 4 the witness of `terminal_alternatives` (a mask cell on Comp(u + 3)) is class 1; a contact cell is
class 1 iff ρ is even. Hence FOR ODD ρ ≥ 5 THE TERMINAL WITNESS IS NOT A FIRST-CONTACT CELL (the commission: "The
theorem leaves its identity relative to the eventual first-contact cells open"); for even ρ ≥ 6 it may or may not
be one (OPEN).

## 4. The identification with the decision domains (NEW; every ingredient KT)
`Node7Domain blank u y` := c_{u+3} y = 1 ∧ y off Γ_{u+2} ∧ ¬ K2 u y. `Node11Domain blank u z` := z ∈ Π_{u+2} ∧ ¬ K2 u z,
where Π_{u+2} = Comp(u + 3) off Γ_{u+2} and Γ_{u+3}. Their docstrings call them "the unknown node-(7) cells" and
"the unknown node-(11) cells".
(T) For odd u < v with D:   ¬ `BlankReturnDataEq (u+2) (v+2)`  ⟺  ∃ x, M x ∧ (`Node7Domain blank u x` ∨
`Node11Domain blank u x`).
 (⟹) `terminal_alternatives`: either ρ = 3, and a contact cell x has c_{u+3} x = 1, count 0 at u + 2
 (`returnMask_visitCount_two_zero`) and ¬ K2 u x (`original_mask_avoids_K2`): x ∈ Node7Domain; or ρ ≥ 4 and some
 mask cell lies on Comp(u + 3), with count 0 at u + 2 and u + 3 (`zero_below`) and off K2_u: x ∈ Node11Domain.
 (⟸) A mask cell in Node7Domain is singly passed at offset 3, so ρ = 3 (`firstSinglePass_three_le`, minimality) and
 the slide fails (`two_step_slide_iff` needs 4 ≤ ρ). A mask cell in Node11Domain lies on Comp(u + 3): the slide
 criterion fails if ρ ≥ 4, and for ρ = 3 it fails anyway.
The same cell is in the corresponding domain of v (same counts, tilings and companions at the offsets ≤ 3; K2_v = K2_u
as sets because the offsets 0 and 1 are below ρ).
What the kernel theorems then say at the witness, for b a side of x's OTHER arc:
 ρ = 3:  `node7_exchange_history`: lap u + 3 exchanges x ⟺ h_u ⟨x,b⟩ = 1; lap v + 3 exchanges x ⟺ h_v ⟨x,b⟩ = 1.
         `exchange_decisions_opposite` (KT) says the two decisions differ: equivalently δ ⟨x,b⟩ = 1. This is F1 of the
         records at u + 2 and v + 2 (`F1_witness` at τ − 1 = 2): the +2 discrepancy.
 ρ ≥ 4:  `node11_history_blank`: parity σ_{u+2} x = 1 + h_u ⟨x,b⟩ and parity σ_{v+2} x = 1 + h_v ⟨x,b⟩; the parities
         differ on M: again δ ⟨x,b⟩ = 1. This is the π field of the records at u + 2 and v + 2 (`shifted_pi_ne` at
         k = 2; for ρ = 4 it is `pi_witness` at τ − 2 = 2).
So THE COMPANION CONTACT FORCED AT A TERMINAL COLLISION IS EXACTLY A REQUEST OF THE EXISTING DECISION LAYER at the
terminal return — node (7′) when ρ = 3, node (11′) when ρ ≥ 4 — AT A CELL WHOSE OTHER ARC LIES ON A CURVE OF supp δ;
the requested bit is the T_u label of that other arc (`Decision.lean`'s header: "an external source supplying
τ_i(K_i(b)) gives p′ directly and π′ as its complement"), and the two actual histories answer it differently. The
terminal alternatives are not a new kind of event: they are the two places where the next record (at u + 2) is not a
function of the permitted data at u.

## 5. Which record sees the witness, and what carries back
ρ = 3, x a contact cell (class 0; role arc on a companion of the ODD lap u + 2, label 0 at u, u + 1, u + 2):
   record at u + 1: π at x (`pi_witness`, τ − 2 = 1; an even-indexed pair, not part of the chain);
   record at u + 2: F1 at x (`F1_witness`) — this is the terminal successor's difference;
   record at u + 3: F0 at x; stage u + 4: rotor at x.
ρ = 4, x a contact cell (class 1; role arc on a fossil of the EVEN lap u + 3, label 1 at u, …, u + 3):
   record at u + 2: π at x (`pi_witness`, τ − 2 = 2) — the terminal successor's difference; u + 3: F1; u + 4: F0;
   stage u + 5: rotor.
ρ ≥ 5, x the witness (class 1; role arc on a fossil of lap u + 3; count 0 at u + 4, so that fossil is NOT absorbed
   into Γ_{u+4} at x):
   record at u + 2: π at x (`shifted_pi_ne` at k = 2, `mask_companion_in_piDom`). Nothing later is established
   about this x before its own first pass, which is at an offset ≥ ρ.
The record at u: arcs0, c0, F0, arcsAtt at T_u; arcs1, c1, F1, arcsFos at T_{u+1}; N; π on Π_u (`stageRecord`). The
only field that reads a symbol parity is π, on Π_u = Comp(u + 1) off Γ_u, Γ_{u+1}; x is not in Π_u and not on Γ_u or
Γ_{u+1} (`returnMask_off_origin_curves`). A class-0 mask cell may lie on a companion of lap u (stored in arcsAtt): that
field holds arcs, equal in both histories, and no parity. NOTHING CARRIES THE BIT BACK: for the record at u to see it,
x would have to be in K2_u, which the collision excludes.

## 6. Is there a separate actual-history contradiction? (none found)
Tested, with the result:
 (i) the role labels (the commission's "odd-lap companion label at u+2 or the even-lap fossil label at u+3,
     transported along the indicated component"): both histories put the SAME label on the role arc (§2(d)); the
     requirement is compatible, not incompatible. On the other arc the labels are λ and λ + 1 and the cell equation
     gives the two parities; no value of λ is excluded (for ρ = 3: lap u + 3 exchanges x iff λ = 1, lap v + 3 iff
     λ = 0; for ρ ≥ 4: parity σ_u x = 1 + λ).
 (ii) the avoidance at offset 1 against the contact at offset 3 (ρ ≥ 4): the T_{u+1}-component of the role arc
     (label 1 at the even stage u + 1) is not attached by lap u + 1, the T_{u+3}-component is attached by lap u + 3.
     These are different tilings; cells of that δ = 0 component may be exchanged by the laps u + 1 and u + 2, and
     nothing proves that the component persists (persistence is known only for the components of supp δ, EP). No
     contradiction.
 (iii) the interval identities on [u, v): the role arc is traversed an even number of times, the other arc an odd
     number, x is singly passed an odd number of times; none of this refers to Comp(u + 2) or Comp(u + 3).
 (iv) the plateau bounds (`gap_bound_parity`, `margin_bound_parity`): they bound ρ against v − u and b_m − v; they are
     satisfied by ρ = 3 and by every larger ρ with v, b_m large enough; no contradiction.
 (v) reflection (EP): M, the contact set and the decisions are mirror-symmetric; no asymmetry to use.

## 7. Verdicts
ρ = 3: no exclusion. New necessary conditions: (c), (d), class 0, x ∈ Node7Domain of u and of v, δ = 1 on the other
arc. ρ = 4: no exclusion; class 1, x ∈ Node11Domain. ρ ≥ 5: no exclusion; the witness is class 1, in Node11Domain,
not absorbed at lap u + 3; for odd ρ it is not a first-contact cell.
OVERALL: the companion contact yields NO additional obstruction. It is identified with a node-(7′)/(11′) request of
the existing decision layer whose answer — the T_u label of the witness's other arc, a curve of supp δ avoiding
every cell of K2_u — differs between the two histories. FIRST UNSUPPORTED IMPLICATION: from "the two histories answer
that request differently" to a contradiction, i.e. that the actual T_u label of a curve avoiding K2_u is determined
by the permitted data at u. Asserted for every terminal collision this is `OddBlankReturnDataInjective`, hence
determination (circular: every collision slides to a terminal one, `terminal_sliding`). A local configuration
consistent with the constraints examined is all that is shown; no occurrence on the blank trajectory is asserted or
excluded.

## 8. Candidates for a later Lean commission (smallest formulations; not implemented)
 (F1) `∀ r p, OnCompanion (lapIter r Parity.blank) p → historyParity Parity.blank blank_blockAligned r p = natParity (r + 1)`.
 (F2) under odd u, v, D, `FirstSinglePass u v ρ`, k < ρ, `returnMask u v x`, `OnCompanion (lapIter (u+k) Parity.blank) ⟨x,s⟩`:
      `labelDifference u v ⟨x,s⟩ = 0`, `historyParity … u ⟨x,s⟩ = natParity k`, and for b off the arc of s:
      `labelDifference u v ⟨x,b⟩ = 1`.
 (F3) (T) above, with odd u < v and D.
 Dependencies: the KT list of §0; no new definition.
