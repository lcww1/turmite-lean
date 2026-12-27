import TurmiteLean.Highways.PlateauSupportCurveRows.Incidence
import TurmiteLean.Parity.ReflectionLap
import TurmiteLean.Parity.ReflectionReturns
import TurmiteLean.Parity.SymmetricPair

/-!
# Support curves at the shortest strict gap: the reflection pairing of support curves, of their incident cells, rows and contacts, and first contacts in reflected pairs (new module)

New in the M2 milestone of 2026-12-14 on support curves at the shortest strict gap. It formalises the commission's
item E (the reflection pairing) and the part of item F that needs no top-right cell; these deductions were not
kernel-checked before this module (the inherited theorems named below were). This module changes no existing module,
definition or theorem statement. It imports the sibling module `TurmiteLean.Highways.PlateauSupportCurveRows.Incidence`
and `TurmiteLean.Parity.ReflectionLap`, `TurmiteLean.Parity.ReflectionReturns` and `TurmiteLean.Parity.SymmetricPair`;
every other declaration it uses is reached through these imports.

**Setting.** As in the sibling module `Incidence`: σ_m is `lapIter m Parity.blank`, T_u is
`tiling (lapIter u Parity.blank)`, h_m(p) is `historyParity Parity.blank blank_blockAligned m p` (by its definition
the parity of the actual crossing counter of `p` at the time of the return `m`), δ is `labelDifference u v`, M is
`returnMask u v`, K(q) is the curve of `q` in T_u, `CurveIncident`, `visitTriple` and `CurveRows` are the definitions
of `Incidence`, and `SinglePass u v ρ x` is the commission's Contact(x). R is `reflectHalfEdge` and R₀ is
`reflectCell`, R₀(a, d) = (a, −1 − d): the RAW reflection, R ⟨x, s⟩ = ⟨R₀ x, `reflectSide` s⟩, which exchanges north
and south and fixes east and west. R₀ x has the OTHER checkerboard colour (`oddColour_reflect`), so the entry pair of
R₀ x is the other pair of sides; this module never reads the entry pair of a reflected cell and never uses the
entry-preserving representative `reflectEntry`: mask membership of R₀ x is compared with that of `x` through the
support-side form of the mask (`returnMask_iff_exists_support_side_of_gap_three`, a side with δ = 1), and the side
`s` of ⟨R₀ x, s⟩ is the image of the side `reflectSide s` of ⟨x, reflectSide s⟩ (`reflect_side_eq`).

**What is proved.**
* `curveConnected_reflect_iff` (E3): for every `u`, R q and R z are connected in T_u exactly when q and z are.
* `curveIncident_reflect_iff` (E4): R₀ x is incident to the curve of R q exactly when x is incident to the curve of q.
* `visitTriple_reflect` (E5): N(R₀ x) = N(x), at every `u` and ρ.
* `curveRows_reflect_iff` (E6): the curve of R q has the row `t` exactly when the curve of q has it.
* `support_curve_reflection_of_gap_three` (E1): under the common hypotheses and δ q = 1: δ(R q) = 1,
  h_u(R q) = h_u(q), q is not connected to R q in T_u, and for every z on the curve of q, R z is on the curve of R q
  and not on the curve of q.
* `singlePass_reflect_iff_of_gap_three` (E7): under the common hypotheses, Contact(R₀ x) iff Contact(x).
* `singlePass_reflected_pair_of_gap_three` (F2): for a contact `y` and any side `s` of `y` with δ = 1: h_u⟨y, s⟩ = 1,
  R₀ y is a contact, R⟨y, s⟩ has δ = 1 and h_u = 1, ⟨y, s⟩ and R⟨y, s⟩ are not connected in T_u, R₀ y ≠ y, and
  0 ≤ y.2 iff (R₀ y).2 ≤ −1: first contacts come in distinct reflected pairs on disconnected support curves with b = 1.
* `first_contact_upper_and_reflected_lower_of_gap_three` (F1): the common hypotheses alone give a contact `y` in a row
  ≥ 0 and a side `s` with all the conclusions of F2, its partner R₀ y in a row ≤ −1; the contact is obtained from
  `FirstSinglePass u v ρ` itself.
The involution on representatives is R (`reflectHalfEdge_involutive`). It pairs curves independently of the
representative: by E3 connected representatives have connected images, so the image curve depends only on the curve;
and by E1 no support curve is its own partner (for EVERY z on the curve of q, R z is off that curve). No quotient
is formed.

**Hypotheses.** E3 to E6 take only the indices and the objects (no parity, no return hypothesis): the stage field at
EVERY lap index is reflection-invariant (`lapIter_reflect` with `blank_reflInvariant`). E1, E7, F2 and F1 take the
six common hypotheses in that order, then their fixed premises. There is no top-right, last-visit, carrying-lap,
terminality, reachability or slide-outcome hypothesis (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation)
and no bound or parity of ρ beyond `FirstSinglePass u v ρ`. The proof of E1 uses the odd indices and the equal return
data only: `u < v`, `FirstSinglePass u v ρ` and the gap equality are named `_huv`, `_hρ` and `_hgap`. E7, F2 and F1
use all six (E7 through the support-side form of the mask, which uses the gap; by paper reasoning E7 should also
follow from the odd indices and the equal return data alone, by arc constancy pairing the two exit sides of `x` with
its two entry sides, which is NOT proved here; the statement is the fixed one).

**How.**
(1) E3: `connected_reflect_iff` for the reflection-invariant field σ_u (`lapIter_reflect u Parity.blank
blank_reflInvariant`). E4: a side ⟨R₀ x, s⟩ is R ⟨x, reflectSide s⟩ (`reflect_side_eq`, `reflectSide_involutive`),
then E3. E5: `visitCount_reflect` at the laps u + ρ, u + ρ + 1 and u + ρ + 2. E6: E4 and E5 through `curveRows_of`
and `curveRows_elim`, with `reflectCell_involutive`.
(2) δ: `labelDifference_reflect` (the third conjunct of `blank_returns_classification`, through
`blankReturnDataEq_iff`) gives δ(R p) = δ(p); `not_meetsLine_of_labelDifference_eq_one` (its fourth conjunct: δ
vanishes on every component meeting the mirror line) keeps a supporting half-edge's curve off the line;
`not_connected_reflect_of_not_meetsLine` then gives ¬ K(q, R q). h_u(R q) = h_u(q) is `historyParity_reflect` at the
return `u`. For z on the curve of q, R z is on the curve of R q by E3, and on the curve of q it would join q to R q.
(3) E7: `returnMask_iff_exists_support_side_of_gap_three` at x and at R₀ x, δ(R p) = δ(p) at the sides, and
`visitCount_reflect` at the lap u + ρ.
(4) F2: the curve of ⟨y, s⟩ is incident to `y`; `support_curve_incident_contact_iff_of_gap_three` (C4) gives
h_u⟨y, s⟩ = 1; E1 at ⟨y, s⟩, E7 at `y`, `reflectCell_ne` and `row_reflect_iff` give the rest. F1: the contact of
`FirstSinglePass u v ρ`, or its reflection when it lies in a row ≤ −1 (`row_upper_of_not_upper`), a supporting side
(`returnMask_iff_exists_support_side_of_gap_three`), and F2.
Where things are read: the stage fields and tilings at the return `u` (E1 to E4, F2, F1) and at the laps u + ρ,
u + ρ + 1 and u + ρ + 2 (E5, E7); the history labels at the returns `u` and `v`; cell rows (the second coordinate)
of `y` and R₀ y. No lap, field, symbol, visit count, counter, label, walk, footprint, tiling, curve or return time is
evaluated at a concrete index: the indices are the variables u, v and ρ and offsets added to them, and the only
arithmetic is on cell rows (Int) by `omega`.

**Inherited, not reproved.** From the sibling module `Incidence`: `CurveIncident`, `visitTriple`, `CurveRows`,
`curveIncident_iff`, `visitTriple_eq`, `curveRows_iff` and `support_curve_incident_contact_iff_of_gap_three` (C4);
`returnMask_iff_exists_support_side_of_gap_three` (`PlateauMaskVisitClassification.SupportSide`); `SinglePass` and
`FirstSinglePass` (`PlateauFirstContact.Contact`); `parity_one_ne_zero` (`PlateauFirstContact.Bounds`);
`labelDifference` and `returnMask` (`PlateauSeparation.Shadow`); `blank_returns_classification`
(`Parity.ReflectionReturns`); `blankReturnDataEq_iff` and `BlankReturnDataEq` (`Parity.ReturnDataBridge`);
`not_connected_reflect_of_not_meetsLine` (`Parity.SymmetricPair`); `MeetsLine` (`Parity.AxisIncidence`);
`visitCount_reflect`, `lapIter_reflect`, `historyParity_reflect` and `blank_reflInvariant` (`Parity.ReflectionLap`);
`reflectCell`, `reflectSide`, `reflectHalfEdge`, `reflectCell_involutive`, `reflectCell_ne`,
`reflectSide_involutive` and `connected_reflect_iff` (`Parity.Reflection`); `historyParity` (`Parity.DecisionDomains`);
`blank` and `blank_blockAligned` (`Parity.Returns`); `lapIter` (`Parity.Transport`); `visitCount` (`Parity.Lap`);
`tiling` (`Parity.Symbols`); `Configuration.curve_equivalence` (`TilingConnectivity`); the constructor `refl` of
`AlternatingGraph.Connected`; `Cell` and `LatticeHalfEdge` (`Lattice`); `Side` (`Matching`); and, from Lean's core
library, among others `Classical.byContradiction`, with the tactic `omega` for the arithmetic on rows.

**Proved again, privately.** From `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` (frozen; its helper
is private): `not_meetsLine_of_labelDifference_eq_one` (its line 90), statement and proof unchanged. `curveRows_of`
and `curveRows_elim` repeat, unchanged, the private helpers of the sibling module `MandatoryRows`. The other private
helpers are new.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists.

**Still open, and outside this module.** The top-right cell, its curve and P3 are treated in the sibling module
`TopRight`; this module says nothing about P3. Whether every support curve has an even incident cell is left open.
The all-odd four-arc obstruction, a fresh P3 forcing or existence audit, longer gaps, base anchors and terminal
reachability are deferred.
-/

namespace TurmiteLean.Highways.PlateauSupportCurveRows
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Step (1): the half-edge ⟨R₀ x, s⟩ is the raw reflection of ⟨x, reflectSide s⟩. -/
private theorem reflect_side_eq (x : Cell) (s : Side) :
    reflectHalfEdge ⟨x, reflectSide s⟩ = (⟨reflectCell x, s⟩ : LatticeHalfEdge) := by
  show (⟨reflectCell x, reflectSide (reflectSide s)⟩ : LatticeHalfEdge) = ⟨reflectCell x, s⟩
  rw [reflectSide_involutive]

/-- The same as in `MandatoryRows`: an incident cell with the triple `t` gives the row `t`. -/
private theorem curveRows_of (u ρ : Nat) (q : LatticeHalfEdge) (t : Nat × Nat × Nat) (x : Cell)
    (hx : CurveIncident u q x) (ht : visitTriple u ρ x = t) : CurveRows u ρ q t := by
  rw [visitTriple_eq u ρ x] at ht
  exact (curveRows_iff u ρ q t).mpr ⟨x, (curveIncident_iff u q x).mp hx, ht⟩

/-- The same as in `MandatoryRows`: a row `t` comes from an incident cell with the triple `t`. -/
private theorem curveRows_elim (u ρ : Nat) (q : LatticeHalfEdge) (t : Nat × Nat × Nat)
    (hr : CurveRows u ρ q t) : ∃ x : Cell, CurveIncident u q x ∧ visitTriple u ρ x = t := by
  obtain ⟨x, hx, ht⟩ := (curveRows_iff u ρ q t).mp hr
  rw [← visitTriple_eq u ρ x] at ht
  exact ⟨x, (curveIncident_iff u q x).mpr hx, ht⟩

/-- **Reflection pairs the curves of the tiling at every lap index.** For every index `u` and half-edges `q` and `z`,
the raw reflections of `q` and `z` are connected in the tiling of the stage field at `u` exactly when `q` and `z`
are: that stage field is reflection-invariant, as the blank start is. -/
theorem curveConnected_reflect_iff (u : Nat) (q z : LatticeHalfEdge) :
    (tiling (lapIter u Parity.blank)).CurveConnected (reflectHalfEdge q) (reflectHalfEdge z) ↔
      (tiling (lapIter u Parity.blank)).CurveConnected q z :=
  connected_reflect_iff (lapIter_reflect u Parity.blank blank_reflInvariant) q z

/-- **Reflection pairs the incident cells.** For every index `u`, half-edge `q` and cell `x`, the reflected cell is
incident to the curve of the reflected half-edge exactly when `x` is incident to the curve of `q`, in the tiling at
`u`. -/
theorem curveIncident_reflect_iff (u : Nat) (q : LatticeHalfEdge) (x : Cell) :
    CurveIncident u (reflectHalfEdge q) (reflectCell x) ↔ CurveIncident u q x := by
  rw [curveIncident_iff, curveIncident_iff]
  constructor
  · intro hs
    obtain ⟨s, hs'⟩ := hs
    rw [← reflect_side_eq x s] at hs'
    exact ⟨reflectSide s, (curveConnected_reflect_iff u q ⟨x, reflectSide s⟩).mp hs'⟩
  · intro hs
    obtain ⟨s, hs'⟩ := hs
    exact ⟨reflectSide s, (curveConnected_reflect_iff u q ⟨x, s⟩).mpr hs'⟩

/-- **Reflection keeps the visit-count triple.** For every `u`, ρ and cell `x`, the reflected cell has the same visit
counts as `x` on the laps u + ρ, u + ρ + 1 and u + ρ + 2. -/
theorem visitTriple_reflect (u ρ : Nat) (x : Cell) : visitTriple u ρ (reflectCell x) = visitTriple u ρ x := by
  rw [visitTriple_eq u ρ (reflectCell x), visitTriple_eq u ρ x,
    visitCount_reflect (lapIter_reflect (u + ρ) Parity.blank blank_reflInvariant) x,
    visitCount_reflect (lapIter_reflect (u + ρ + 1) Parity.blank blank_reflInvariant) x,
    visitCount_reflect (lapIter_reflect (u + ρ + 2) Parity.blank blank_reflInvariant) x]

/-- **Reflection keeps the rows of a curve.** For every `u`, ρ, half-edge `q` and triple `t`, the curve of the
reflected half-edge has the row `t` at `u` exactly when the curve of `q` has it. -/
theorem curveRows_reflect_iff (u ρ : Nat) (q : LatticeHalfEdge) (t : Nat × Nat × Nat) :
    CurveRows u ρ (reflectHalfEdge q) t ↔ CurveRows u ρ q t := by
  constructor
  · intro hr
    obtain ⟨x, hx, ht⟩ := curveRows_elim u ρ (reflectHalfEdge q) t hr
    have hx' : CurveIncident u (reflectHalfEdge q) (reflectCell (reflectCell x)) := by
      rw [reflectCell_involutive]
      exact hx
    exact curveRows_of u ρ q t (reflectCell x) ((curveIncident_reflect_iff u q (reflectCell x)).mp hx')
      ((visitTriple_reflect u ρ x).trans ht)
  · intro hr
    obtain ⟨x, hx, ht⟩ := curveRows_elim u ρ q t hr
    exact curveRows_of u ρ (reflectHalfEdge q) t (reflectCell x) ((curveIncident_reflect_iff u q x).mpr hx)
      ((visitTriple_reflect u ρ x).trans ht)

/-- Step (2): δ is reflection-invariant (the third conjunct of `blank_returns_classification`). -/
private theorem labelDifference_reflect (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (p : LatticeHalfEdge) : labelDifference u v (reflectHalfEdge p) = labelDifference u v p := by
  obtain ⟨hV, hrot, hrec⟩ := (blankReturnDataEq_iff u v).mp h
  exact (blank_returns_classification u v hu hv hV hrot hrec).2.2.1 p

/-- Proved again (`TopRightCell.lean` line 90, unchanged): the curve of a supporting half-edge does not meet the
line. -/
private theorem not_meetsLine_of_labelDifference_eq_one (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) :
    ¬ MeetsLine (tiling (lapIter u Parity.blank)) q := by
  intro hm
  obtain ⟨hV, hrot, hrec⟩ := (blankReturnDataEq_iff u v).mp h
  have hz : labelDifference u v q = 0 := (blank_returns_classification u v hu hv hV hrot hrec).2.2.2.1 q hm
  exact parity_one_ne_zero (hq.symm.trans hz)

/-- **The reflection pairing of support curves.** For odd return indices `u < v` of the blank start with equal return
data, least single-pass offset ρ and `v = u + ρ + 3`, and a half-edge `q` with label difference 1: its raw reflection
has label difference 1 and the same actual history label at `u` as `q`; `q` is not connected to its reflection in the
tiling at `u`; and for every half-edge `z` connected to `q`, the reflection of `z` is connected to the reflection of
`q` and not to `q`. The proof uses the odd indices and the equal return data only. -/
theorem support_curve_reflection_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (_huv : u < v) (h : BlankReturnDataEq u v) (_hρ : FirstSinglePass u v ρ) (_hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) :
    labelDifference u v (reflectHalfEdge q) = 1 ∧
      historyParity Parity.blank blank_blockAligned u (reflectHalfEdge q) =
        historyParity Parity.blank blank_blockAligned u q ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q (reflectHalfEdge q) ∧
      ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z →
        ((tiling (lapIter u Parity.blank)).CurveConnected (reflectHalfEdge q) (reflectHalfEdge z) ∧
          ¬ (tiling (lapIter u Parity.blank)).CurveConnected q (reflectHalfEdge z)) := by
  have hnc : ¬ (tiling (lapIter u Parity.blank)).CurveConnected q (reflectHalfEdge q) :=
    not_connected_reflect_of_not_meetsLine (tiling (lapIter u Parity.blank)) q
      (not_meetsLine_of_labelDifference_eq_one u v hu hv h q hq)
  refine ⟨(labelDifference_reflect u v hu hv h q).trans hq,
    historyParity_reflect Parity.blank blank_blockAligned blank_reflInvariant u q, hnc, fun z hz => ?_⟩
  have hRz := (curveConnected_reflect_iff u q z).mpr hz
  refine ⟨hRz, fun hqz => hnc ?_⟩
  exact (Configuration.curve_equivalence _).trans hqz ((Configuration.curve_equivalence _).symm hRz)

/-- **Reflection pairs the first contacts.** Under the hypotheses of `support_curve_reflection_of_gap_three`, the
reflected cell of `x` is a mask cell passed exactly once by the lap u + ρ (`SinglePass u v ρ`) exactly when `x` is. -/
theorem singlePass_reflect_iff_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell) :
    SinglePass u v ρ (reflectCell x) ↔ SinglePass u v ρ x := by
  have hmask : returnMask u v (reflectCell x) ↔ returnMask u v x := by
    rw [PlateauMaskVisitClassification.returnMask_iff_exists_support_side_of_gap_three u v ρ hu hv huv h hρ hgap
        (reflectCell x),
      PlateauMaskVisitClassification.returnMask_iff_exists_support_side_of_gap_three u v ρ hu hv huv h hρ hgap x]
    constructor
    · intro hs
      obtain ⟨s, hs'⟩ := hs
      refine ⟨reflectSide s, ?_⟩
      rw [← labelDifference_reflect u v hu hv h ⟨x, reflectSide s⟩, reflect_side_eq x s]
      exact hs'
    · intro hs
      obtain ⟨s, hs'⟩ := hs
      exact ⟨reflectSide s, (labelDifference_reflect u v hu hv h ⟨x, s⟩).trans hs'⟩
  have hcount : visitCount (lapIter (u + ρ) Parity.blank) (reflectCell x) =
      visitCount (lapIter (u + ρ) Parity.blank) x :=
    visitCount_reflect (lapIter_reflect (u + ρ) Parity.blank blank_reflInvariant) x
  constructor
  · intro hs
    exact ⟨hmask.mp hs.1, hcount.symm.trans hs.2⟩
  · intro hs
    exact ⟨hmask.mpr hs.1, hcount.trans hs.2⟩

/-- Row arithmetic: a cell is in a row ≥ 0 exactly when its reflection is in a row ≤ −1. -/
private theorem row_reflect_iff (y : Cell) : 0 ≤ y.2 ↔ (reflectCell y).2 ≤ -1 := by
  show 0 ≤ y.2 ↔ -1 - y.2 ≤ -1
  omega

/-- Row arithmetic: a cell not in a row ≥ 0 has its reflection in a row ≥ 0. -/
private theorem row_upper_of_not_upper (y : Cell) (hy : ¬ 0 ≤ y.2) : 0 ≤ (reflectCell y).2 := by
  show 0 ≤ -1 - y.2
  omega

/-- **First contacts come in distinct reflected pairs on disconnected support curves.** Under the hypotheses of
`support_curve_reflection_of_gap_three`, for a cell `y` with `SinglePass u v ρ y` and any side `s` of `y` with label
difference 1: the actual history label of ⟨y, s⟩ at `u` is 1; the reflected cell is a contact; the reflected
half-edge has label difference 1 and history label 1; ⟨y, s⟩ and its reflection are not connected in the tiling at
`u`; the reflected cell differs from `y`; and `y` lies in a row ≥ 0 exactly when its reflection lies in a row ≤ −1. -/
theorem singlePass_reflected_pair_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (y : Cell) (hy : SinglePass u v ρ y) (s : Side) (hs : labelDifference u v ⟨y, s⟩ = 1) :
    historyParity Parity.blank blank_blockAligned u ⟨y, s⟩ = 1 ∧ SinglePass u v ρ (reflectCell y) ∧
      labelDifference u v (reflectHalfEdge ⟨y, s⟩) = 1 ∧
      historyParity Parity.blank blank_blockAligned u (reflectHalfEdge ⟨y, s⟩) = 1 ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected ⟨y, s⟩ (reflectHalfEdge ⟨y, s⟩) ∧
      reflectCell y ≠ y ∧ (0 ≤ y.2 ↔ (reflectCell y).2 ≤ -1) := by
  have hyq : CurveIncident u ⟨y, s⟩ y := (curveIncident_iff u ⟨y, s⟩ y).mpr ⟨s, .refl _⟩
  have hb : historyParity Parity.blank blank_blockAligned u ⟨y, s⟩ = 1 :=
    ((support_curve_incident_contact_iff_of_gap_three u v ρ hu hv huv h hρ hgap ⟨y, s⟩ hs y hyq).mp hy).2
  obtain ⟨hδR, hhR, hnc, -⟩ := support_curve_reflection_of_gap_three u v ρ hu hv huv h hρ hgap ⟨y, s⟩ hs
  exact ⟨hb, (singlePass_reflect_iff_of_gap_three u v ρ hu hv huv h hρ hgap y).mpr hy, hδR, hhR.trans hb, hnc,
    reflectCell_ne y, row_reflect_iff y⟩

/-- **The common hypotheses alone give a contact in a row ≥ 0 and its reflected partner in a row ≤ −1.** Under the
hypotheses of `support_curve_reflection_of_gap_three`, there are a cell `y` in a row ≥ 0 with `SinglePass u v ρ y` and
a side `s` with label difference 1, whose reflected cell is a contact in a row ≤ −1, such that ⟨y, s⟩ and its
reflection both have label difference 1 and actual history label 1 at `u` and are not connected in the tiling at `u`.
The contact comes from `FirstSinglePass u v ρ` itself. -/
theorem first_contact_upper_and_reflected_lower_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) :
    ∃ y : Cell, ∃ s : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ SinglePass u v ρ (reflectCell y) ∧
      (reflectCell y).2 ≤ -1 ∧ labelDifference u v ⟨y, s⟩ = 1 ∧
      historyParity Parity.blank blank_blockAligned u ⟨y, s⟩ = 1 ∧
      labelDifference u v (reflectHalfEdge ⟨y, s⟩) = 1 ∧
      historyParity Parity.blank blank_blockAligned u (reflectHalfEdge ⟨y, s⟩) = 1 ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected ⟨y, s⟩ (reflectHalfEdge ⟨y, s⟩) := by
  obtain ⟨y₀, hy₀⟩ := hρ.1
  obtain ⟨y, hy, hrow⟩ : ∃ y : Cell, SinglePass u v ρ y ∧ 0 ≤ y.2 := by
    by_cases h0 : 0 ≤ y₀.2
    · exact ⟨y₀, hy₀, h0⟩
    · exact ⟨reflectCell y₀, (singlePass_reflect_iff_of_gap_three u v ρ hu hv huv h hρ hgap y₀).mpr hy₀,
        row_upper_of_not_upper y₀ h0⟩
  obtain ⟨s, hs⟩ :=
    (PlateauMaskVisitClassification.returnMask_iff_exists_support_side_of_gap_three u v ρ hu hv huv h hρ hgap y).mp
      hy.1
  obtain ⟨hb, hyR, hδR, hhR, hnc, -, hrowiff⟩ :=
    singlePass_reflected_pair_of_gap_three u v ρ hu hv huv h hρ hgap y hy s hs
  exact ⟨y, s, hy, hrow, hyR, hrowiff.mp hrow, hs, hb, hδR, hhR, hnc⟩

#print axioms curveConnected_reflect_iff
#print axioms curveIncident_reflect_iff
#print axioms visitTriple_reflect
#print axioms curveRows_reflect_iff
#print axioms support_curve_reflection_of_gap_three
#print axioms singlePass_reflect_iff_of_gap_three
#print axioms singlePass_reflected_pair_of_gap_three
#print axioms first_contact_upper_and_reflected_lower_of_gap_three

end TurmiteLean.Highways.PlateauSupportCurveRows
