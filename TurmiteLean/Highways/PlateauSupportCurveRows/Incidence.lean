import TurmiteLean.Highways.PlateauMaskVisitClassification.Classification

/-!
# Support curves at the shortest strict gap: incidence, the label and history along a support curve, mask cells as incident cells, and the row of an incident cell (new module)

New in the M2 milestone of 2026-12-14 on support curves at the shortest strict gap. It formalises the deductions
(a1) to (a5) of section 2 of the paper audit `docs/m2_support_curve_row_coexistence_audit.md` and the reading of
(a6) at one incident cell, which until this module were paper reasoning and not kernel-checked (the inherited
theorems named below were). This module changes no existing module, definition or theorem statement. It imports
`TurmiteLean.Highways.PlateauMaskVisitClassification.Classification` only; every other declaration it uses is reached
through that import.

**Setting.** For return indices `u` and `v` of the blank start, t(i) is
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`, the time of the return `i` of the actual walk
`W Parity.blank`; σ_m is `lapIter m Parity.blank`, the stage field at `m`; T_u is `tiling (lapIter u Parity.blank)`,
the tiling of the stage field at the return `u`; h_m(p) is `historyParity Parity.blank blank_blockAligned m p`, by
its definition the `Fin 2` value of
`(W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport m)).counters p % 2`: the parity of
the actual crossing counter of the half-edge `p` at the return time t(m). δ is `labelDifference u v`, by its
definition δ p = h_u(p) + h_v(p) in `Fin 2`; M is `returnMask u v`, by its definition `changeMask δ`, the cells whose
two entry sides carry different values of δ. n_m(x) is `visitCount (lapIter m Parity.blank) x`, by its definition
the number of the two FIXED entry half-edges ⟨x, (entryPair (oddColour x)).1⟩ and ⟨x, (entryPair (oddColour x)).2⟩
that lie on the origin curve of σ_m (one per arc of `x`; a count says how many arcs, not which). r is u + ρ, written
out and never defined. A half-edge `q` SUPPORTS when δ q = 1. K(q) is the set of half-edges `z` with
`(tiling (lapIter u Parity.blank)).CurveConnected q z`: the curve of `q` in T_u, a fixed set of lattice half-edges.
b is h_u(q), an absolute history bit, kept distinct from δ. p(x) is `parity (lapIter u Parity.blank x)`, the parity
of the symbol of `x` at the return `u`; odd and even cells refer to this symbol, not to the checkerboard colour.

**Definitions (new, transparent; their meanings are exposed by the four theorems named with them).**
* `CurveIncident u q x`: some side `s` of `x` has ⟨x, s⟩ in K(q); incidence is by any half-edge of `x`.
  `curveIncident_iff` states the meaning (`Iff.rfl`).
* `visitTriple u ρ x`: the triple (n_r(x), n_{r+1}(x), n_{r+2}(x)) of exact natural numbers, the visit counts of `x`
  on the laps u + ρ, u + ρ + 1 and u + ρ + 2. `visitTriple_eq` states the meaning (`rfl`).
* `CurveRows u ρ q t`: some cell incident to K(q) has the triple `t`. `curveRows_iff` states the meaning (`Iff.rfl`).
Later steps open these definitions only through those three theorems.

**What is proved.** Under the common hypotheses `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`,
`FirstSinglePass u v ρ` and `v = u + ρ + 3`:
* `support_curve_label_and_history_of_gap_three` (A1), for every half-edge `q` with δ q = 1: every `z` in K(q)
  has δ z = 1 and h_u(z) = h_u(q).
* `support_curve_incident_cell_of_gap_three` (A2), for every half-edge `q` with δ q = 1: every cell `x` incident to K(q)
  lies in M; a side of `x` lies in K(q) exactly when it has label difference 1; and some side `s` with label
  difference 1 has a mate in T_u different from `s`, the sides of `x` in K(q) being exactly `s` and that mate: the two
  ends of the one supporting arc of `x`.
* `returnMask_iff_incident_to_support_curve_of_gap_three` (A3), for every cell: a cell lies in M exactly when it is
  incident to the curve of some half-edge with label difference 1.
* `support_curves_connected_of_common_incident_cell_of_gap_three` (A4), for two half-edges with label difference 1: two
  supporting half-edges with a common incident cell are connected in T_u.
* `support_curves_incident_cells_disjoint_of_gap_three` (A5), for two half-edges with label difference 1: two supporting
  half-edges that are not connected in T_u have no common incident cell.
* `support_curve_incident_cell_rows_of_gap_three` (C5), for every half-edge `q` with δ q = 1: at a cell `x` incident to
  K(q), (p(x), b) is (0, 0), (0, 1), (1, 0) or (1, 1) exactly when `visitTriple u ρ x` is (0, 0, 1), (0, 1, 0),
  (0, 1, 2) or (1, 2, 0) respectively: the accepted four-row table, with the label of the curve in place of the label
  of a chosen side.
* `support_curve_incident_contact_iff_of_gap_three` (C4), for every half-edge `q` with δ q = 1: at a cell `x` incident
  to K(q), `SinglePass u v ρ x` holds exactly when p(x) = 1 and b = 1.

**Hypotheses.** A1 to A5, C5 and C4 take the six common hypotheses in that order. Then A1 takes `q`, `z`, δ q = 1
and the connection of `q` to `z` in T_u; A2, C5 and C4 take `q`, δ q = 1, a cell `x` and its incidence to the curve
of `q`; A3 takes a cell `x` only; A4 takes `q`, `q'`, δ q = 1, δ q' = 1, a cell `x` and its incidence to both curves;
A5 takes `q`, `q'`, δ q = 1, δ q' = 1, the failure of `CurveConnected q q'` in T_u and a cell `x`. There is no
top-right, first-contact-at-x, exchange, last-visit, carrying-lap, terminality, reachability or slide-outcome hypothesis
(neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation), no hypothesis on a lap carrying a named half-edge, and
no bound or parity of ρ beyond `FirstSinglePass u v ρ`. The proof of A1 does not use `u < v`, `FirstSinglePass u v ρ` or
the gap equality: those three arguments are named `_huv`, `_hρ` and `_hgap` (the unused-variable linter), and the
statement is the fixed one. Every other theorem uses all six. The three meaning theorems have no hypotheses.

**How.**
(1) A1, step (a1) and (a2) of the audit: `labelDifference_admissible` makes δ an admissible change of the stage
field at `u`, and `AdmissibleChange.constant_on_connected` makes it constant along the curves of T_u, so δ z = δ q = 1;
`history_constant_on_curve` equates the actual crossing counters of `q` and `z` modulo 2 at the return time t(u), and
`history_eq_of_connected` turns this into h_u(q) = h_u(z) (`Fin.ext`).
(2) A2, step (a3): from a side ⟨x, s⟩ in K(q), A1 gives δ ⟨x, s⟩ = 1, and
`returnMask_iff_exists_support_side_of_gap_three` puts `x` in M; `returnMask_support_is_one_arc_of_gap_three` gives
the supporting entry side s₀, the inequality of its mate in T_u, and the supporting sides of `x` as s₀ and its mate.
A side in K(q) supports by A1; conversely a supporting side lies on the arc of ⟨x, s⟩ in T_u, so
`connected_of_same_arc` (one tile-mate step of `CurveConnected`, with the table `eq_or_eq_mate_table` over tiles and
sides) puts it in K(q).
(3) A3: one direction is the first conjunct of A2; for the other, `returnMask_iff_exists_support_side_of_gap_three`
gives a supporting side ⟨x, s⟩, which is incident to its own curve.
(4) A4, step (a4): a side ⟨x, s'⟩ in K(q') supports by A1, so it lies in K(q) by A2, and `curve_equivalence` joins
`q` to `q'`. A5 is its contrapositive.
(5) C5, steps (a5) and (a6): a side ⟨x, s⟩ in K(q) supports and has h_u(⟨x, s⟩) = h_u(q) by A1; the second conjunct of
`returnMask_visit_classification_of_gap_three` at that side gives the four rows as conjunctions of three count
equalities, and `triple_eq_iff` turns each into an equality of triples.
(6) C4: `singlePass_iff_odd_symbol_and_support_history_one_of_gap_three` reduces `SinglePass u v ρ x` to p(x) = 1 and
a supporting side with label 1 at `u`; by A2 every supporting side of `x` lies in K(q), and by A1 its label is b.
Where things are read: δ and the history labels at half-edges of K(q) and of the cell `x`, the labels at the return
`u` (and, inside δ, at the return `v`); the tiling T_u only; the symbol of `x` at the return `u`; the visit counts of
`x` at the laps u + ρ, u + ρ + 1 and u + ρ + 2 (C5, through the inherited classification) and at the lap u + ρ (C4,
inside `SinglePass`). No lap, field, symbol, visit count, counter, label, walk, footprint, tiling, curve or return time
is evaluated at a concrete index: the indices are the variables u, v and ρ and the offsets 1 and 2 added to u + ρ, and
the one table ranges over tiles and sides.

**Inherited, not reproved.** `returnMask_iff_exists_support_side_of_gap_three` and
`returnMask_support_is_one_arc_of_gap_three` (`PlateauMaskVisitClassification.SupportSide`);
`returnMask_visit_classification_of_gap_three` and
`singlePass_iff_odd_symbol_and_support_history_one_of_gap_three` (`PlateauMaskVisitClassification.Classification`);
`SinglePass` and `FirstSinglePass` (`PlateauFirstContact.Contact`); `labelDifference`, `returnMask` and
`labelDifference_admissible` (`PlateauSeparation.Shadow`); `AdmissibleChange` and
`AdmissibleChange.constant_on_connected` (`Parity.AdmissibleChange`); `history_constant_on_curve` (`Parity.History`);
`historyParity` (`Parity.DecisionDomains`); `blank` and `blank_blockAligned` (`Parity.Returns`); `BlankReturnDataEq`
(`Parity.ReturnDataBridge`); `lapIter` (`Parity.Transport`); `visitCount` (`Parity.Lap`); `tiling` and `parity`
(`Parity.Symbols`); `Tile` and `Tile.mate` (`TruchetTiles`); `Configuration.CurveConnected`,
`Configuration.curve_equivalence` and `Configuration.internal` (`TilingConnectivity`); the constructors of
`AlternatingGraph.Connected` (`AlternatingGraph`); `Cell` and `LatticeHalfEdge` (`Lattice`); `Side` (`Matching`);
and, from Lean's core library, among others `Fin.ext`, `Or.inl`, `Or.inr` and `Iff.rfl`, with the tactic `decide`
for the one table.

**Proved again, privately.** Nothing: no private helper of a frozen module is proved again here, and the four private
helpers of this module are new.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists, nor that a support curve or a mask cell exists, nor that any row occurs.

**Still open, and outside this module.** An odd cell on every support curve, the mandatory rows and first contact on
a curve are proved in the sibling module `MandatoryRows`, the chronology of the laps in [u, v) in `Chronology`. This
module does not claim that an even cell lies on every support curve, and it says nothing about P3. The all-odd
four-arc obstruction, a fresh P3 forcing or existence audit, longer gaps, base anchors and terminal reachability are
deferred.
-/

namespace TurmiteLean.Highways.PlateauSupportCurveRows
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- I(q, x): the cell `x` is incident to the curve of `q` in the tiling of the stage field at the return `u`: some
half-edge ⟨x, s⟩ of `x` is connected to `q` in T_u (incidence by any half-edge). -/
def CurveIncident (u : Nat) (q : LatticeHalfEdge) (x : Cell) : Prop :=
  ∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected q ⟨x, s⟩

/-- N(x): the visit counts of `x` on the laps u + ρ, u + ρ + 1 and u + ρ + 2, as exact natural numbers (each the
number of entry half-edges of `x` on the origin curve of that lap's stage field). -/
noncomputable def visitTriple (u ρ : Nat) (x : Cell) : Nat × Nat × Nat :=
  (visitCount (lapIter (u + ρ) Parity.blank) x, visitCount (lapIter (u + ρ + 1) Parity.blank) x,
    visitCount (lapIter (u + ρ + 2) Parity.blank) x)

/-- Rows(q, t): some cell incident to the curve of `q` at the return `u` has the count triple `t`. -/
def CurveRows (u ρ : Nat) (q : LatticeHalfEdge) (t : Nat × Nat × Nat) : Prop :=
  ∃ x : Cell, CurveIncident u q x ∧ visitTriple u ρ x = t

/-- **The meaning of `CurveIncident`.** A cell `x` is incident to the curve of `q` at the return `u` exactly when some
side `s` of `x` gives a half-edge ⟨x, s⟩ connected to `q` in the tiling of the stage field at `u`. -/
theorem curveIncident_iff (u : Nat) (q : LatticeHalfEdge) (x : Cell) :
    CurveIncident u q x ↔ ∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected q ⟨x, s⟩ :=
  Iff.rfl

/-- **The meaning of `visitTriple`.** The triple of a cell is the triple of its exact visit counts on the laps
u + ρ, u + ρ + 1 and u + ρ + 2. -/
theorem visitTriple_eq (u ρ : Nat) (x : Cell) :
    visitTriple u ρ x = (visitCount (lapIter (u + ρ) Parity.blank) x,
      visitCount (lapIter (u + ρ + 1) Parity.blank) x, visitCount (lapIter (u + ρ + 2) Parity.blank) x) :=
  rfl

/-- **The meaning of `CurveRows`.** The curve of `q` at the return `u` has the row `t` exactly when some cell with a
side connected to `q` in the tiling at `u` has the visit-count triple `t` on the laps u + ρ, u + ρ + 1, u + ρ + 2. -/
theorem curveRows_iff (u ρ : Nat) (q : LatticeHalfEdge) (t : Nat × Nat × Nat) :
    CurveRows u ρ q t ↔ ∃ x : Cell, (∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected q ⟨x, s⟩) ∧
      (visitCount (lapIter (u + ρ) Parity.blank) x, visitCount (lapIter (u + ρ + 1) Parity.blank) x,
        visitCount (lapIter (u + ρ + 2) Parity.blank) x) = t :=
  Iff.rfl

/-- Step (1): the actual history label at the return `u` is constant along the curves of T_u. -/
private theorem history_eq_of_connected (u : Nat) {p z : LatticeHalfEdge}
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected p z) :
    historyParity Parity.blank blank_blockAligned u p = historyParity Parity.blank blank_blockAligned u z :=
  Fin.ext (history_constant_on_curve Parity.blank blank_blockAligned u hz)

/-- **The label difference and the history label are constant along a support curve.** For odd return indices
`u < v` of the blank start with equal return data, least single-pass offset ρ and `v = u + ρ + 3`, and a half-edge
`q` with label difference 1 (the sum of its actual history labels at the two returns, each the parity of an actual
crossing counter at a return time), every half-edge `z` connected to `q` in the tiling of the stage field at `u` has
label difference 1 and the same actual history label at `u` as `q`. The proof uses the odd indices and the equal
return data only. -/
theorem support_curve_label_and_history_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (_huv : u < v) (h : BlankReturnDataEq u v) (_hρ : FirstSinglePass u v ρ) (_hgap : v = u + ρ + 3)
    (q z : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected q z) :
    labelDifference u v z = 1 ∧
      historyParity Parity.blank blank_blockAligned u z = historyParity Parity.blank blank_blockAligned u q :=
  ⟨((labelDifference_admissible u v hu hv h).constant_on_connected hz).symm.trans hq,
    (history_eq_of_connected u hz).symm⟩

/-- Step (2), a table over tiles and sides: two sides each equal to `a` or its mate are equal or mates. -/
private theorem eq_or_eq_mate_table (t : Tile) (a s s' : Side) (hs : s = a ∨ s = t.mate a)
    (hs' : s' = a ∨ s' = t.mate a) : s' = s ∨ s' = t.mate s := by
  cases t <;> cases a <;> cases s <;> cases s' <;> revert hs hs' <;> decide

/-- Step (2): a side on the arc of ⟨x, s⟩ in a tiling lies on the curve of ⟨x, s⟩ (one tile-mate step). -/
private theorem connected_of_same_arc (T : Configuration) (q : LatticeHalfEdge) (x : Cell) (s s' a : Side)
    (hs : s = a ∨ s = (T x).mate a) (hs' : s' = a ∨ s' = (T x).mate a) (hq : T.CurveConnected q ⟨x, s⟩) :
    T.CurveConnected q ⟨x, s'⟩ := by
  rcases eq_or_eq_mate_table (T x) a s s' hs hs' with e | e
  · rw [e]
    exact hq
  · rw [e]
    exact hq.repairing

/-- **A cell incident to a support curve is a mask cell, and its sides on the curve are the two ends of its one
supporting arc.** Under the hypotheses of `support_curve_label_and_history_of_gap_three`, for a half-edge `q` with
label difference 1 and a cell `x` incident to the curve of `q` in the tiling at `u`: `x` lies in the return mask; a
side of `x` gives a half-edge connected to `q` exactly when that half-edge has label difference 1; and there is a
side `s` with label difference 1 whose mate in the tiling at `u` is a different side, such that the sides of `x` on
the curve of `q` are exactly `s` and that mate. -/
theorem support_curve_incident_cell_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) (x : Cell) (hx : CurveIncident u q x) :
    returnMask u v x ∧
      (∀ s : Side, ((tiling (lapIter u Parity.blank)).CurveConnected q ⟨x, s⟩ ↔
        labelDifference u v ⟨x, s⟩ = 1)) ∧
      ∃ s : Side, labelDifference u v ⟨x, s⟩ = 1 ∧ (tiling (lapIter u Parity.blank) x).mate s ≠ s ∧
        ∀ s' : Side, ((tiling (lapIter u Parity.blank)).CurveConnected q ⟨x, s'⟩ ↔
          (s' = s ∨ s' = (tiling (lapIter u Parity.blank) x).mate s)) := by
  obtain ⟨s, hs⟩ := (curveIncident_iff u q x).mp hx
  have hδs := (support_curve_label_and_history_of_gap_three u v ρ hu hv huv h hρ hgap q ⟨x, s⟩ hq hs).1
  have hmask := (PlateauMaskVisitClassification.returnMask_iff_exists_support_side_of_gap_three u v ρ hu hv huv h
    hρ hgap x).mpr ⟨s, hδs⟩
  obtain ⟨s₀, -, -, hne, hsides⟩ :=
    PlateauMaskVisitClassification.returnMask_support_is_one_arc_of_gap_three u v ρ hu hv huv h hρ hgap x hmask
  have hK : ∀ s' : Side, ((tiling (lapIter u Parity.blank)).CurveConnected q ⟨x, s'⟩ ↔
      labelDifference u v ⟨x, s'⟩ = 1) := by
    intro s'
    constructor
    · intro hs'
      exact (support_curve_label_and_history_of_gap_three u v ρ hu hv huv h hρ hgap q ⟨x, s'⟩ hq hs').1
    · intro hδ'
      exact connected_of_same_arc (tiling (lapIter u Parity.blank)) q x s s' s₀ ((hsides s).mp hδs)
        ((hsides s').mp hδ') hs
  exact ⟨hmask, hK, s₀, (hsides s₀).mpr (Or.inl rfl), hne, fun s' => (hK s').trans (hsides s')⟩

/-- **The return mask is the set of cells incident to support curves.** Under the hypotheses of
`support_curve_label_and_history_of_gap_three`, a cell `x` lies in the return mask exactly when it is incident, in
the tiling at `u`, to the curve of some half-edge with label difference 1. -/
theorem returnMask_iff_incident_to_support_curve_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell) :
    returnMask u v x ↔ ∃ q : LatticeHalfEdge, labelDifference u v q = 1 ∧ CurveIncident u q x := by
  constructor
  · intro hx
    obtain ⟨s, hs⟩ :=
      (PlateauMaskVisitClassification.returnMask_iff_exists_support_side_of_gap_three u v ρ hu hv huv h hρ hgap
        x).mp hx
    exact ⟨⟨x, s⟩, hs, (curveIncident_iff u ⟨x, s⟩ x).mpr ⟨s, .refl _⟩⟩
  · intro hq
    obtain ⟨q, hq1, hxq⟩ := hq
    exact (support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq1 x hxq).1

/-- **A common incident cell joins two support curves.** Under the hypotheses of
`support_curve_label_and_history_of_gap_three`, two half-edges `q` and `q'` with label difference 1 and a cell `x`
incident to the curves of both in the tiling at `u` give `q` connected to `q'` in that tiling. -/
theorem support_curves_connected_of_common_incident_cell_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1)
    (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ)
    (hgap : v = u + ρ + 3) (q q' : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hq' : labelDifference u v q' = 1) (x : Cell) (hx : CurveIncident u q x) (hx' : CurveIncident u q' x) :
    (tiling (lapIter u Parity.blank)).CurveConnected q q' := by
  obtain ⟨s', hs'⟩ := (curveIncident_iff u q' x).mp hx'
  have hδ' := (support_curve_label_and_history_of_gap_three u v ρ hu hv huv h hρ hgap q' ⟨x, s'⟩ hq' hs').1
  have hqs' := ((support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hx).2.1 s').mpr hδ'
  exact (Configuration.curve_equivalence _).trans hqs' ((Configuration.curve_equivalence _).symm hs')

/-- **Disconnected support curves have disjoint incident cells.** Under the hypotheses of
`support_curve_label_and_history_of_gap_three`, two half-edges `q` and `q'` with label difference 1 that are not
connected in the tiling at `u` have no common incident cell. -/
theorem support_curves_incident_cells_disjoint_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q q' : LatticeHalfEdge) (hq : labelDifference u v q = 1) (hq' : labelDifference u v q' = 1)
    (hne : ¬ (tiling (lapIter u Parity.blank)).CurveConnected q q') (x : Cell) :
    ¬ (CurveIncident u q x ∧ CurveIncident u q' x) :=
  fun hb => hne (support_curves_connected_of_common_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q q' hq
    hq' x hb.1 hb.2)

/-- Step (5): a triple of natural numbers equals (a, b, c) exactly when its three entries do. -/
private theorem triple_eq_iff (c₀ c₁ c₂ a b c : Nat) :
    ((c₀, c₁, c₂) : Nat × Nat × Nat) = (a, b, c) ↔ (c₀ = a ∧ c₁ = b ∧ c₂ = c) := by
  constructor
  · intro e
    injection e with e₀ e'
    injection e' with e₁ e₂
    exact ⟨e₀, e₁, e₂⟩
  · intro e
    rw [e.1, e.2.1, e.2.2]

/-- **The row of a cell incident to a support curve.** Under the hypotheses of
`support_curve_label_and_history_of_gap_three`, for a half-edge `q` with label difference 1 and a cell `x` incident to
its curve in the tiling at `u`, write p for the parity of the symbol of `x` at the return `u` and b for the actual
history label of `q` at `u`: the visit-count triple of `x` on the laps u + ρ, u + ρ + 1 and u + ρ + 2 is (0, 0, 1),
(0, 1, 0), (0, 1, 2) or (1, 2, 0) exactly when (p, b) is (0, 0), (0, 1), (1, 0) or (1, 1) respectively. -/
theorem support_curve_incident_cell_rows_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) (x : Cell) (hx : CurveIncident u q x) :
    ((parity (lapIter u Parity.blank x) = 0 ∧ historyParity Parity.blank blank_blockAligned u q = 0) ↔
        visitTriple u ρ x = (0, 0, 1)) ∧
      ((parity (lapIter u Parity.blank x) = 0 ∧ historyParity Parity.blank blank_blockAligned u q = 1) ↔
        visitTriple u ρ x = (0, 1, 0)) ∧
      ((parity (lapIter u Parity.blank x) = 1 ∧ historyParity Parity.blank blank_blockAligned u q = 0) ↔
        visitTriple u ρ x = (0, 1, 2)) ∧
      ((parity (lapIter u Parity.blank x) = 1 ∧ historyParity Parity.blank blank_blockAligned u q = 1) ↔
        visitTriple u ρ x = (1, 2, 0)) := by
  obtain ⟨s, hs⟩ := (curveIncident_iff u q x).mp hx
  obtain ⟨hδs, hhs⟩ := support_curve_label_and_history_of_gap_three u v ρ hu hv huv h hρ hgap q ⟨x, s⟩ hq hs
  have hmask := (support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hx).1
  obtain ⟨r₁, r₂, r₃, r₄⟩ :=
    (PlateauMaskVisitClassification.returnMask_visit_classification_of_gap_three u v ρ hu hv huv h hρ hgap x
      hmask).2 s hδs
  rw [hhs] at r₁ r₂ r₃ r₄
  rw [visitTriple_eq, triple_eq_iff, triple_eq_iff, triple_eq_iff, triple_eq_iff]
  exact ⟨r₁, r₂, r₃, r₄⟩

/-- **First contact at a cell incident to a support curve.** Under the hypotheses of
`support_curve_label_and_history_of_gap_three`, for a half-edge `q` with label difference 1 and a cell `x` incident
to its curve in the tiling at `u`: `x` is a mask cell passed exactly once by the lap u + ρ (`SinglePass u v ρ x`)
exactly when the symbol of `x` at the return `u` is odd and the actual history label of `q` at `u` is 1. -/
theorem support_curve_incident_contact_iff_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) (x : Cell) (hx : CurveIncident u q x) :
    SinglePass u v ρ x ↔
      (parity (lapIter u Parity.blank x) = 1 ∧ historyParity Parity.blank blank_blockAligned u q = 1) := by
  have hA2 := support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hx
  rw [PlateauMaskVisitClassification.singlePass_iff_odd_symbol_and_support_history_one_of_gap_three u v ρ hu hv huv
    h hρ hgap x]
  constructor
  · intro hps
    obtain ⟨hp, s, hs, hb⟩ := hps
    have hqs := (hA2.2.1 s).mpr hs
    have he := (support_curve_label_and_history_of_gap_three u v ρ hu hv huv h hρ hgap q ⟨x, s⟩ hq hqs).2
    exact ⟨hp, he.symm.trans hb⟩
  · intro hpb
    obtain ⟨hp, hb⟩ := hpb
    obtain ⟨s, hs⟩ := (curveIncident_iff u q x).mp hx
    obtain ⟨hδ, he⟩ := support_curve_label_and_history_of_gap_three u v ρ hu hv huv h hρ hgap q ⟨x, s⟩ hq hs
    exact ⟨hp, s, hδ, he.trans hb⟩

#print axioms curveIncident_iff
#print axioms visitTriple_eq
#print axioms curveRows_iff
#print axioms support_curve_label_and_history_of_gap_three
#print axioms support_curve_incident_cell_of_gap_three
#print axioms returnMask_iff_incident_to_support_curve_of_gap_three
#print axioms support_curves_connected_of_common_incident_cell_of_gap_three
#print axioms support_curves_incident_cells_disjoint_of_gap_three
#print axioms support_curve_incident_cell_rows_of_gap_three
#print axioms support_curve_incident_contact_iff_of_gap_three

end TurmiteLean.Highways.PlateauSupportCurveRows
