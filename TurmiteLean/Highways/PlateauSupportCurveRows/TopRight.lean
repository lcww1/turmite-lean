import TurmiteLean.Highways.PlateauSupportCurveRows.MandatoryRows
import TurmiteLean.Highways.PlateauSupportCurveRows.Reflection
import TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide
import TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory
import TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit
import TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell
import TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap

/-!
# Support curves at the shortest strict gap: the curve C★ of the prescribed top-right cell, its rows by the parity of the last visiting lap, its contacts, and the pointwise and universal forms of P3 (new module)

New in the M2 milestone of 2026-12-14 on support curves at the shortest strict gap. It formalises the part of the
commission's item F that concerns the top-right cell, and its items G and H: the deductions of section 6, steps (e1)
to (e7), of the paper audit `docs/m2_support_curve_row_coexistence_audit.md` as the commission restates them, and the
equivalence of P3 with the absence of the row (0, 1, 2) on C★ from its step (e10) (the commission corrects other
statements of its steps (e8) to (e10): among the declarations those corrections rest on are, in this module,
`topRight_curve_contacts_of_gap_three`, `topRight_curve_contacts_and_mask_rows_of_gap_three` and
`topRight_curve_alternatives_by_last_pass_of_gap_three`, and in the sibling module `Bounds` the lower bounds; the
corrected wording itself is the report's, not this module's).
Until this module these were paper reasoning and not kernel-checked (the inherited theorems named below were).
This module changes no existing module, definition or theorem statement. It imports the sibling modules
`MandatoryRows` and `Reflection` (and through them `Incidence`) and the inherited modules
`PlateauSouthSupportSide.SouthSide`, `PlateauNorthEdgeHistory.ColumnHistory`, `PlateauLastVisitSupportArcs.LastVisit`,
`PlateauLowerRowSeparation.TopRightCell` and `PlateauFirstContactVisitCount.ShortestGap`.

**Setting.** As in the sibling modules: σ_m is `lapIter m Parity.blank`, T_u is `tiling (lapIter u Parity.blank)`,
h_m(p) is `historyParity Parity.blank blank_blockAligned m p` (the parity of the actual crossing counter of `p` at the
time of the return `m`), δ is `labelDifference u v`, M is `returnMask u v`, n_m(x) is
`visitCount (lapIter m Parity.blank) x`, N is `visitTriple u ρ`, Rows is `CurveRows u ρ`, I is `CurveIncident u` and
Contact is `SinglePass u v ρ`. t(i) is `returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`. Top(u, v, c)
is the top-right conjunction written out as the premise `hc` (F1's, `ColumnHistory.lean` lines 206 to 219): `c` lies
in `walkFootprint Parity.blank (t u) (t v)`, has the maximal row, and the maximal column on that row. qS is
⟨c, south⟩, qN is ⟨(c.1, c.2 + 1), south⟩ (the north edge of `c` from the neighbouring cell) and C★ is the curve of
qS in T_u; b = h_u(qS). The prescribed `c` is a premise of every theorem here, never asserted to exist. The last
visiting lap k of `c` is any `k` with k < u, 0 < n_k(c) and n_m(c) = 0 for k < m < u.

**What is proved.** Under the common hypotheses `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`,
`FirstSinglePass u v ρ` and `v = u + ρ + 3` and Top(u, v, c):
* `topRight_curve_contacts_of_gap_three` (F3): every contact incident to C★ lies in a row ≥ 0, and some contact in a
  row ≤ −1 is not incident to C★ (a first-contact witness outside C★).
* `topRight_curve_rows_by_last_pass_parity_of_gap_three` (G1): a last visiting lap k exists, and for EVERY such k:
  k even ↔ b = 1 ↔ Rows(C★) = {(0,1,0), (1,2,0)}, k odd ↔ b = 0 ↔ Rows(C★) = {(0,0,1), (0,1,2)} (each set as
  `∀ t, Rows t ↔ (t = A ∨ t = B)`, each link in both directions), N(c) = (0,1,0) ↔ k even and N(c) = (0,0,1) ↔ k odd.
* `topRight_curve_witnesses_of_gap_three` (G2): p(c) = 0, `c` is incident to C★, n_{u+ρ}(c) = 0, N(c) = (0,1,0) ↔ b = 1,
  N(c) = (0,0,1) ↔ b = 0, and a cell x ≠ c incident to C★ with p(x) = 1 and N(x) = (1,2,0) if b = 1, (0,1,2) if b = 0.
* `topRight_curve_contacts_and_mask_rows_of_gap_three` (G3): if b = 1, a contact incident to C★ (sharing), a contact
  not incident to C★ (nonsharing), and mask cells with the rows (0,1,0) and (1,2,0); if b = 0, no contact is incident
  to C★, and mask cells with the rows (0,0,1), (0,1,2) and (1,2,0).
* `topRight_curve_alternatives_by_last_pass_of_gap_three` (G4): for one last visiting lap k, the two alternatives as
  one disjunction, each with the parity of k, both history labels, N(c), the exact row pair, the distinct odd witness
  (a contact in the first alternative) and the contact statements.
* `topRight_north_history_one_iff_of_gap_three` (H1): h_u(qN) = 1 ↔ ¬ Rows(qS, (0,1,2)) ↔ ∃ y, I(qS, y) ∧ Contact(y)
  ↔ ∃ x, I(qS, x) ∧ 0 < n_{u+ρ}(x) ↔ ∀ x, I(qS, x) → p(x) = 1 → n_{u+ρ}(x) = 1, link by link, with no last-lap premise.
* `topRight_sharing_forms_of_gap_three` (H2): a contact incident to C★ exists iff the inherited sharing form (a
  contact y in a row ≥ 0 with a side b, δ⟨y, b⟩ = 1, connected to qS) holds, iff qS lies on the origin curve of the
  lap u + ρ + 1.
* `p3_iff_no_row_012_on_topRight_curve` (H3): the universal statement "for all u, v, ρ, c with the common hypotheses
  and Top, h_u(qN) = 1" (P3 as the commission states it) is equivalent to "for all u, v, ρ, c with the common
  hypotheses and Top, C★ has no row (0,1,2)", with all variables bound on each side. P3 is no premise here, and the
  theorem settles neither side.

**Hypotheses.** F3, G1 to G4, H1 and H2 take the six common hypotheses in that order, then `c` and Top (G4 also a last
visiting lap `k` with its three clauses). No theorem takes a parity of k, a sharing witness, a carrying lap, a
terminality, reachability or slide-outcome hypothesis (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation),
or a bound or parity of ρ beyond `FirstSinglePass u v ρ`. H3 has no hypothesis: both sides bind u, v, ρ and c. Every
fixed hypothesis is used.

**How.**
(1) The cell c★: `topRight_cell_facts` gathers δ(qS) = 1 (`topRight_cell_south_support_side`), p(c) = 0 and
h_u(qS) = h_u(qN) (F1, `topRight_cell_even_and_south_history_eq_north_history`), the incidence of `c` to C★ (qS
itself), c ∈ M (A2), its row by b (C5, the rows (0,0,1) and (0,1,0) of an even cell) and n_{u+ρ}(c) = 0.
(2) F3: an incident cell has a side on C★ with δ = 1 (A1); `topRight_cell_not_connected_lower_support` forbids such a
side in a row ≤ −1, so every cell incident to C★, contact or not, lies in a row ≥ 0 (`row_le_neg_one_of_not_nonneg`).
F1 of the sibling module `Reflection` gives a contact whose reflected partner, a contact, lies in a row ≤ −1; by the
first part it is not incident to C★.
(3) G1: the existence of k is `topRight_cell_north_history_eq_natParity_last_pass`; for a given k,
`topRight_cell_side_history_eq_natParity_last_pass` at the south side gives b = natParity (k + 1), and
`natParity_succ_cases` turns this into the parity of k; `topRight_rowsets` gives the two row-set equivalences from
C12 (the mandatory row and the exclusions) and C5 at c★ (c★'s even row is in Rows(C★), and the even rows of the two
classes differ, `rows_distinct`). The lap k is bound once, by the quantifier, and every conclusion is about it.
(4) G2: (1), B on C★ for the odd witness (it differs from `c`, whose symbol is even, `ne_of_parity`) and C5 at it.
G3: C3 for the sharing contact, F3 for the nonsharing one, C4 to exclude every contact on C★ when b = 0, (1) and G2 for
the rows on C★, and `contact_row` for (1,2,0) at the contact of `FirstSinglePass`. G4: G1 at the given k, G2, G3, C4
for the contact at the odd witness, and the parity of k (`Nat.mod_two_eq_zero_or_one`).
(5) H1: F1 replaces h_u(qN) by b; C12 gives b = 1 ↔ ¬ Rows(qS, (0,1,2)); C3 gives the next two links; for the last,
C5 at an odd incident cell (row (1,2,0)) and, in the converse, B: the curve has an odd incident cell, so the
universal statement is not vacuous. H2: A1 and F3 give the explicit supporting side and the row ≥ 0; the inherited
`topRight_cell_shares_iff_onGamma_succ` links that sharing form to qS on the origin curve of the lap u + ρ + 1. H3:
the first link of H1 at every tuple.
Where things are read: the history labels at the return `u` (and, inside δ, at `v`); the stage field and the tiling
at `u`; the visit counts at the laps u + ρ, u + ρ + 1 and u + ρ + 2 (through N) and at the lap u + ρ; the visit counts
of `c` at the laps k and k < m < u (only inside the inherited last-visit theorems, at the variable k); Γ at the lap
u + ρ + 1 (H2); cell rows and columns inside the premise Top. No lap, field, symbol, visit count, counter, label, walk,
footprint, tiling, curve or return time is evaluated at a concrete index; the tables are over count triples and
`Fin 2`.

**Inherited, not reproved.** From the sibling modules: `CurveIncident`, `visitTriple`, `CurveRows`,
`curveIncident_iff`, `visitTriple_eq`, `curveRows_iff`, `support_curve_label_and_history_of_gap_three` (A1),
`support_curve_incident_cell_of_gap_three` (A2), `support_curve_incident_cell_rows_of_gap_three` (C5) and
`support_curve_incident_contact_iff_of_gap_three` (C4) (`Incidence`); `support_curve_has_odd_cell_of_gap_three` (B),
`support_curve_rows_of_gap_three` (C12) and `support_curve_history_one_iff_contact_of_gap_three` (C3)
(`MandatoryRows`); `first_contact_upper_and_reflected_lower_of_gap_three` (F1) (`Reflection`). From the library:
`topRight_cell_south_support_side` (`PlateauSouthSupportSide.SouthSide`);
`topRight_cell_even_and_south_history_eq_north_history` (`PlateauNorthEdgeHistory.ColumnHistory`);
`topRight_cell_side_history_eq_natParity_last_pass` and `topRight_cell_north_history_eq_natParity_last_pass`
(`PlateauLastVisitSupportArcs.LastVisit`); `topRight_cell_not_connected_lower_support`
(`PlateauLowerRowSeparation.TopRightCell`); `topRight_cell_shares_iff_onGamma_succ`
(`PlateauFirstContactVisitCount.ShortestGap`); `returnMask_iff_exists_support_side_of_gap_three`
(`PlateauMaskVisitClassification.SupportSide`); `SinglePass` and `FirstSinglePass` (`PlateauFirstContact.Contact`);
`parity_one_ne_zero` (`PlateauFirstContact.Bounds`); `labelDifference` and `returnMask` (`PlateauSeparation.Shadow`);
`walkFootprint` (`Parity.NonRepetition`); `returnTime`, `blank` and `blank_blockAligned` (`Parity.Returns`);
`historyParity` (`Parity.DecisionDomains`); `lapIter` and `natParity` (`Parity.Transport`); `OnGamma` and
`visitCount` (`Parity.Lap`); `parity`, `tiling` and `parity_cases` (`Parity.Symbols`); `reflectCell`
(`Parity.Reflection`); `Cell` and `LatticeHalfEdge` (`Lattice`); `Side` (`Matching`); and, from Lean's core library,
among others `Fin.ext`, `Nat.mod_two_eq_zero_or_one`, `Nat.zero_lt_one` and `Classical.byContradiction`, with the
tactics `omega` for the arithmetic on rows and indices and `decide` for the table of count triples.

**Proved again, privately.** No private helper of a frozen module is proved again here. `triple_eq_iff` and
`curveRows_of` repeat, unchanged, private helpers of the sibling modules `Incidence` and `MandatoryRows`. The other
private helpers are new.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists, nor that a top-right cell exists beyond the premise, nor which alternative
of G4 occurs.

**Still open, and outside this module.** P3 itself: whether the hypotheses force h_u(qN) = 1 (equivalently k even, or
no row (0,1,2) on C★) is NOT decided here. The presence of a curve with b = 0 when k is even, and of the row (0,1,0)
anywhere when k is odd, are not decided. No theorem claims that every contact in a row ≥ 0 lies on C★. The lower
bounds on curves and mask cells are in the sibling module `Bounds`. The all-odd four-arc obstruction, a fresh P3
forcing or existence audit, longer gaps, base anchors and terminal reachability are deferred.
-/

namespace TurmiteLean.Highways.PlateauSupportCurveRows
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- The same table as in `Incidence`: a count triple equals (a, b, c) exactly when its three entries do. -/
private theorem triple_eq_iff (c₀ c₁ c₂ a b c : Nat) :
    ((c₀, c₁, c₂) : Nat × Nat × Nat) = (a, b, c) ↔ (c₀ = a ∧ c₁ = b ∧ c₂ = c) := by
  constructor
  · intro e
    injection e with e₀ e'
    injection e' with e₁ e₂
    exact ⟨e₀, e₁, e₂⟩
  · intro e
    rw [e.1, e.2.1, e.2.2]

/-- The same as in `MandatoryRows`: an incident cell with the triple `t` gives the row `t`. -/
private theorem curveRows_of (u ρ : Nat) (q : LatticeHalfEdge) (t : Nat × Nat × Nat) (x : Cell)
    (hx : CurveIncident u q x) (ht : visitTriple u ρ x = t) : CurveRows u ρ q t := by
  rw [visitTriple_eq u ρ x] at ht
  exact (curveRows_iff u ρ q t).mpr ⟨x, (curveIncident_iff u q x).mp hx, ht⟩

/-- A table of count triples: the rows that must be told apart are different. -/
private theorem rows_distinct :
    ((0, 0, 1) : Nat × Nat × Nat) ≠ (0, 1, 0) ∧ ((0, 0, 1) : Nat × Nat × Nat) ≠ (1, 2, 0) ∧
      ((0, 1, 0) : Nat × Nat × Nat) ≠ (0, 0, 1) ∧ ((0, 1, 0) : Nat × Nat × Nat) ≠ (0, 1, 2) ∧
      ((0, 1, 2) : Nat × Nat × Nat) ≠ (0, 1, 0) ∧ ((0, 1, 2) : Nat × Nat × Nat) ≠ (1, 2, 0) := by
  decide

/-- Index arithmetic: natParity (k + 1) is 1 exactly for even k and 0 exactly for odd k. -/
private theorem natParity_succ_cases (k : Nat) :
    (natParity (k + 1) = 1 ↔ k % 2 = 0) ∧ (natParity (k + 1) = 0 ↔ k % 2 = 1) := by
  refine ⟨⟨fun e => ?_, fun e => Fin.ext (show (k + 1) % 2 = 1 by omega)⟩,
    ⟨fun e => ?_, fun e => Fin.ext (show (k + 1) % 2 = 0 by omega)⟩⟩
  · have e' : (k + 1) % 2 = 1 := congrArg Fin.val e
    omega
  · have e' : (k + 1) % 2 = 0 := congrArg Fin.val e
    omega

/-- Row arithmetic: a row that is not ≥ 0 is ≤ −1. -/
private theorem row_le_neg_one_of_not_nonneg (y : Cell) (hy : ¬ 0 ≤ y.2) : y.2 ≤ -1 := by
  omega

/-- Row arithmetic: a row ≤ −1 is not ≥ 0. -/
private theorem row_not_nonneg_of_le_neg_one (y : Cell) (hy : y.2 ≤ -1) : ¬ 0 ≤ y.2 := by
  omega

/-- Two cells with symbols of different parity at `u` are different. -/
private theorem ne_of_parity (u : Nat) (x c : Cell) (hx : parity (lapIter u Parity.blank x) = 1)
    (hc : parity (lapIter u Parity.blank c) = 0) : x ≠ c := by
  intro e
  rw [e] at hx
  exact parity_one_ne_zero (hx.symm.trans hc)

/-- Step (1): δ(qS) = 1, p(c) = 0, h_u(qS) = h_u(qN), c incident to C★, c ∈ M, its row by b, n_{u+ρ}(c) = 0. -/
private theorem topRight_cell_facts (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    labelDifference u v ⟨c, Side.south⟩ = 1 ∧ parity (lapIter u Parity.blank c) = 0 ∧
      historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ =
        historyParity Parity.blank blank_blockAligned u ⟨(c.1, c.2 + 1), Side.south⟩ ∧
      CurveIncident u ⟨c, Side.south⟩ c ∧ returnMask u v c ∧
      (visitTriple u ρ c = (0, 1, 0) ↔ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1) ∧
      (visitTriple u ρ c = (0, 0, 1) ↔ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0) ∧
      visitCount (lapIter (u + ρ) Parity.blank) c = 0 := by
  have hqS := PlateauSouthSupportSide.topRight_cell_south_support_side u v hu hv huv h c hc
  obtain ⟨hp, hcol⟩ :=
    PlateauNorthEdgeHistory.topRight_cell_even_and_south_history_eq_north_history u v hu hv huv h c hc
  have hcI : CurveIncident u ⟨c, Side.south⟩ c := (curveIncident_iff u ⟨c, Side.south⟩ c).mpr ⟨Side.south, .refl _⟩
  have hM := (support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS c hcI).1
  obtain ⟨r₀₀, r₀₁, -, -⟩ :=
    support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS c hcI
  have hN1 : visitTriple u ρ c = (0, 1, 0) ↔ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1 :=
    ⟨fun e => (r₀₁.mpr e).2, fun hb => r₀₁.mp ⟨hp, hb⟩⟩
  have hN0 : visitTriple u ρ c = (0, 0, 1) ↔ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0 :=
    ⟨fun e => (r₀₀.mpr e).2, fun hb => r₀₀.mp ⟨hp, hb⟩⟩
  have hr : visitCount (lapIter (u + ρ) Parity.blank) c = 0 := by
    rcases parity_cases (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩) with hb | hb
    · have t := hN0.mpr hb
      rw [visitTriple_eq u ρ c] at t
      exact ((triple_eq_iff _ _ _ _ _ _).mp t).1
    · have t := hN1.mpr hb
      rw [visitTriple_eq u ρ c] at t
      exact ((triple_eq_iff _ _ _ _ _ _).mp t).1
  exact ⟨hqS, hp, hcol, hcI, hM, hN1, hN0, hr⟩

/-- Step (3): the two row sets of C★ as equivalences with b = 1 and with b = 0 (C12, C5 at c★, `rows_distinct`). -/
private theorem topRight_rowsets (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1 ↔
      (∀ t : Nat × Nat × Nat, (CurveRows u ρ ⟨c, Side.south⟩ t ↔ (t = (0, 1, 0) ∨ t = (1, 2, 0))))) ∧
    (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0 ↔
      (∀ t : Nat × Nat × Nat, (CurveRows u ρ ⟨c, Side.south⟩ t ↔ (t = (0, 0, 1) ∨ t = (0, 1, 2))))) := by
  obtain ⟨hqS, -, -, hcI, -, hN1, hN0, -⟩ := topRight_cell_facts u v ρ hu hv huv h hρ hgap c hc
  obtain ⟨c0, c1⟩ := support_curve_rows_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS
  obtain ⟨d₁, d₂, d₃, d₄, -, -⟩ := rows_distinct
  have hrowc : CurveRows u ρ ⟨c, Side.south⟩ (visitTriple u ρ c) := curveRows_of u ρ _ _ c hcI rfl
  constructor
  · constructor
    · intro hb t
      obtain ⟨hmand, hexcl⟩ := c1 hb
      refine ⟨hexcl t, fun ht => ?_⟩
      rcases ht with e | e
      · rw [e]
        exact curveRows_of u ρ _ _ c hcI (hN1.mpr hb)
      · rw [e]
        exact hmand
    · intro hset
      rcases parity_cases (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩) with hb | hb
      · have hmem := (hset (visitTriple u ρ c)).mp hrowc
        rw [hN0.mpr hb] at hmem
        rcases hmem with e | e
        · exact absurd e d₁
        · exact absurd e d₂
      · exact hb
  · constructor
    · intro hb t
      obtain ⟨hmand, hexcl⟩ := c0 hb
      refine ⟨hexcl t, fun ht => ?_⟩
      rcases ht with e | e
      · rw [e]
        exact curveRows_of u ρ _ _ c hcI (hN0.mpr hb)
      · rw [e]
        exact hmand
    · intro hset
      rcases parity_cases (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩) with hb | hb
      · exact hb
      · have hmem := (hset (visitTriple u ρ c)).mp hrowc
        rw [hN1.mpr hb] at hmem
        rcases hmem with e | e
        · exact absurd e d₃
        · exact absurd e d₄

/-- Step (4): the contact of `FirstSinglePass` is a mask cell with the row (1, 2, 0) (C4 and C5 on its own curve). -/
private theorem contact_row (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) :
    ∃ x : Cell, returnMask u v x ∧ visitTriple u ρ x = (1, 2, 0) := by
  obtain ⟨y, hy⟩ := hρ.1
  obtain ⟨s, hs⟩ :=
    (PlateauMaskVisitClassification.returnMask_iff_exists_support_side_of_gap_three u v ρ hu hv huv h hρ hgap y).mp
      hy.1
  have hyq : CurveIncident u ⟨y, s⟩ y := (curveIncident_iff u ⟨y, s⟩ y).mpr ⟨s, .refl _⟩
  obtain ⟨hp, hb⟩ := (support_curve_incident_contact_iff_of_gap_three u v ρ hu hv huv h hρ hgap ⟨y, s⟩ hs y hyq).mp hy
  obtain ⟨-, -, -, r₁₁⟩ := support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap ⟨y, s⟩ hs y hyq
  exact ⟨y, hy.1, r₁₁.mp ⟨hp, hb⟩⟩

/-- **The contacts of the curve of the top-right cell.** For odd return indices `u < v` of the blank start with equal
return data, least single-pass offset ρ and `v = u + ρ + 3`, and a top-right cell `c` of the half-open walk footprint
of the return times of `u` and `v`: every contact (`SinglePass u v ρ`) incident to the curve of the south side of `c`
in the tiling at `u` lies in a row ≥ 0, and some contact in a row ≤ −1 is not incident to that curve. -/
theorem topRight_curve_contacts_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    (∀ y : Cell, SinglePass u v ρ y → CurveIncident u ⟨c, Side.south⟩ y → 0 ≤ y.2) ∧
      (∃ y : Cell, SinglePass u v ρ y ∧ y.2 ≤ -1 ∧ ¬ CurveIncident u ⟨c, Side.south⟩ y) := by
  have hqS := PlateauSouthSupportSide.topRight_cell_south_support_side u v hu hv huv h c hc
  have hup : ∀ y : Cell, SinglePass u v ρ y → CurveIncident u ⟨c, Side.south⟩ y → 0 ≤ y.2 := by
    intro y _hy hyI
    obtain ⟨b, hb⟩ := (curveIncident_iff u ⟨c, Side.south⟩ y).mp hyI
    have hδ := (support_curve_label_and_history_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ ⟨y, b⟩
      hqS hb).1
    apply Classical.byContradiction
    intro hneg
    exact PlateauLowerRowSeparation.topRight_cell_not_connected_lower_support u v hu hv huv h c hc y
      (row_le_neg_one_of_not_nonneg y hneg) b hδ Side.south hb
  refine ⟨hup, ?_⟩
  obtain ⟨y, -, -, -, hyR, hrowR, -⟩ := first_contact_upper_and_reflected_lower_of_gap_three u v ρ hu hv huv h hρ hgap
  exact ⟨reflectCell y, hyR, hrowR,
    fun hI => row_not_nonneg_of_le_neg_one (reflectCell y) hrowR (hup (reflectCell y) hyR hI)⟩

/-- **The rows of the curve of the top-right cell by the parity of the last visiting lap.** Under the hypotheses of
`topRight_curve_contacts_of_gap_three`, a last lap `k < u` visiting `c` before `u` exists; and for EVERY such `k`:
`k` is even exactly when the actual history label b of the south side of `c` at `u` is 1, exactly when the rows of its
curve are exactly (0, 1, 0) and (1, 2, 0); `k` is odd exactly when b = 0, exactly when the rows are exactly (0, 0, 1)
and (0, 1, 2); and the triple of `c` is (0, 1, 0) exactly when `k` is even and (0, 0, 1) exactly when `k` is odd. -/
theorem topRight_curve_rows_by_last_pass_parity_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    (∃ k : Nat, (k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0))) ∧
      ∀ k : Nat, (k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
        (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0)) →
        ((k % 2 = 0 ↔ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1) ∧
          (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1 ↔
            (∀ t : Nat × Nat × Nat, (CurveRows u ρ ⟨c, Side.south⟩ t ↔ (t = (0, 1, 0) ∨ t = (1, 2, 0))))) ∧
          (k % 2 = 1 ↔ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0) ∧
          (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0 ↔
            (∀ t : Nat × Nat × Nat, (CurveRows u ρ ⟨c, Side.south⟩ t ↔ (t = (0, 0, 1) ∨ t = (0, 1, 2))))) ∧
          (visitTriple u ρ c = (0, 1, 0) ↔ k % 2 = 0) ∧ (visitTriple u ρ c = (0, 0, 1) ↔ k % 2 = 1)) := by
  obtain ⟨-, -, -, -, -, hN1, hN0, -⟩ := topRight_cell_facts u v ρ hu hv huv h hρ hgap c hc
  obtain ⟨hset1, hset0⟩ := topRight_rowsets u v ρ hu hv huv h hρ hgap c hc
  refine ⟨?_, fun k hk => ?_⟩
  · obtain ⟨k, hku, hpos, hzero, -⟩ :=
      PlateauLastVisitSupportArcs.topRight_cell_north_history_eq_natParity_last_pass u v hu hv huv h c hc
    exact ⟨k, hku, hpos, hzero⟩
  · have hS := PlateauLastVisitSupportArcs.topRight_cell_side_history_eq_natParity_last_pass u v hu hv huv h c hc
      k hk Side.south
    obtain ⟨n1, n0⟩ := natParity_succ_cases k
    have e1 : k % 2 = 0 ↔ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1 := by
      rw [hS]
      exact n1.symm
    have e0 : k % 2 = 1 ↔ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0 := by
      rw [hS]
      exact n0.symm
    exact ⟨e1, hset1, e0, hset0, hN1.trans e1.symm, hN0.trans e0.symm⟩

/-- **The even-cell and odd-cell witnesses on the curve of the top-right cell.** Under the hypotheses of
`topRight_curve_contacts_of_gap_three`, with b the actual history label of the south side of `c` at `u`: the symbol of
`c` at `u` is even; `c` is incident to the curve of its south side; the lap u + ρ does not visit `c`; the triple of `c`
is (0, 1, 0) exactly when b = 1 and (0, 0, 1) exactly when b = 0; and some cell `x ≠ c` incident to that curve has an
odd symbol at `u`, with the triple (1, 2, 0) when b = 1 and (0, 1, 2) when b = 0. -/
theorem topRight_curve_witnesses_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    parity (lapIter u Parity.blank c) = 0 ∧ CurveIncident u ⟨c, Side.south⟩ c ∧
      visitCount (lapIter (u + ρ) Parity.blank) c = 0 ∧
      (visitTriple u ρ c = (0, 1, 0) ↔ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1) ∧
      (visitTriple u ρ c = (0, 0, 1) ↔ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0) ∧
      ∃ x : Cell, x ≠ c ∧ CurveIncident u ⟨c, Side.south⟩ x ∧ parity (lapIter u Parity.blank x) = 1 ∧
        (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1 → visitTriple u ρ x = (1, 2, 0)) ∧
        (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0 → visitTriple u ρ x = (0, 1, 2)) := by
  obtain ⟨hqS, hp, -, hcI, -, hN1, hN0, hr⟩ := topRight_cell_facts u v ρ hu hv huv h hρ hgap c hc
  obtain ⟨x, s, hxs, hpx⟩ := support_curve_has_odd_cell_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS
  have hxI : CurveIncident u ⟨c, Side.south⟩ x := (curveIncident_iff u ⟨c, Side.south⟩ x).mpr ⟨s, hxs⟩
  obtain ⟨-, -, r₁₀, r₁₁⟩ :=
    support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS x hxI
  exact ⟨hp, hcI, hr, hN1, hN0, x, ne_of_parity u x c hpx hp, hxI, hpx, fun hb => r₁₁.mp ⟨hpx, hb⟩,
    fun hb => r₁₀.mp ⟨hpx, hb⟩⟩

/-- **The contacts and the rows across the mask, by the label of the curve of the top-right cell.** Under the
hypotheses of `topRight_curve_contacts_of_gap_three`, with b the actual history label of the south side of `c` at `u`:
if b = 1, some contact is incident to the curve of that south side, some contact is not, and mask cells with the
triples (0, 1, 0) and (1, 2, 0) exist; if b = 0, no contact is incident to that curve, and mask cells with the triples
(0, 0, 1), (0, 1, 2) and (1, 2, 0) exist. -/
theorem topRight_curve_contacts_and_mask_rows_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1 →
      ((∃ y : Cell, SinglePass u v ρ y ∧ CurveIncident u ⟨c, Side.south⟩ y) ∧
        (∃ y : Cell, SinglePass u v ρ y ∧ ¬ CurveIncident u ⟨c, Side.south⟩ y) ∧
        (∃ x : Cell, returnMask u v x ∧ visitTriple u ρ x = (0, 1, 0)) ∧
        (∃ x : Cell, returnMask u v x ∧ visitTriple u ρ x = (1, 2, 0)))) ∧
      (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0 →
        ((∀ y : Cell, SinglePass u v ρ y → ¬ CurveIncident u ⟨c, Side.south⟩ y) ∧
          (∃ x : Cell, returnMask u v x ∧ visitTriple u ρ x = (0, 0, 1)) ∧
          (∃ x : Cell, returnMask u v x ∧ visitTriple u ρ x = (0, 1, 2)) ∧
          (∃ x : Cell, returnMask u v x ∧ visitTriple u ρ x = (1, 2, 0)))) := by
  obtain ⟨hqS, -, -, -, hM, hN1, hN0, -⟩ := topRight_cell_facts u v ρ hu hv huv h hρ hgap c hc
  obtain ⟨x, s, hxs, hpx⟩ := support_curve_has_odd_cell_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS
  have hxI : CurveIncident u ⟨c, Side.south⟩ x := (curveIncident_iff u ⟨c, Side.south⟩ x).mpr ⟨s, hxs⟩
  have hxM := (support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS x hxI).1
  obtain ⟨-, -, r₁₀, -⟩ :=
    support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS x hxI
  obtain ⟨hC1, -⟩ := support_curve_history_one_iff_contact_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS
  have h120 := contact_row u v ρ hu hv huv h hρ hgap
  obtain ⟨-, hout⟩ := topRight_curve_contacts_of_gap_three u v ρ hu hv huv h hρ hgap c hc
  refine ⟨fun hb => ⟨?_, ?_, ⟨c, hM, hN1.mpr hb⟩, h120⟩,
    fun hb => ⟨?_, ⟨c, hM, hN0.mpr hb⟩, ⟨x, hxM, r₁₀.mp ⟨hpx, hb⟩⟩, h120⟩⟩
  · obtain ⟨y, hyI, hyS⟩ := hC1.mp hb
    exact ⟨y, hyS, hyI⟩
  · obtain ⟨y, hyS, -, hyI⟩ := hout
    exact ⟨y, hyS, hyI⟩
  · intro y hyS hyI
    have hb1 :=
      ((support_curve_incident_contact_iff_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS y hyI).mp
        hyS).2
    exact parity_one_ne_zero (hb1.symm.trans hb)

/-- **The two alternatives for one last visiting lap.** Under the hypotheses of `topRight_curve_contacts_of_gap_three`
and for a last lap `k < u` visiting `c` before `u`: either `k` is even, the history labels of the south sides of `c`
and of the cell above `c` are 1 at `u`, the triple of `c` is (0, 1, 0), the rows of the curve of the south side of `c`
are exactly (0, 1, 0) and (1, 2, 0), some odd cell `x ≠ c` of that curve has the triple (1, 2, 0) and is a contact, and
some contact is not on that curve; or `k` is odd, both labels are 0, the triple of `c` is (0, 0, 1), the rows are
exactly (0, 0, 1) and (0, 1, 2), some odd cell `x ≠ c` of the curve has the triple (0, 1, 2), no contact is on the
curve, and some mask cell has the triple (1, 2, 0). -/
theorem topRight_curve_alternatives_by_last_pass_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1))
    (k : Nat) (hk : k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0)) :
    (k % 2 = 0 ∧ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1 ∧
        historyParity Parity.blank blank_blockAligned u ⟨(c.1, c.2 + 1), Side.south⟩ = 1 ∧
        visitTriple u ρ c = (0, 1, 0) ∧
        (∀ t : Nat × Nat × Nat, (CurveRows u ρ ⟨c, Side.south⟩ t ↔ (t = (0, 1, 0) ∨ t = (1, 2, 0)))) ∧
        (∃ x : Cell, x ≠ c ∧ CurveIncident u ⟨c, Side.south⟩ x ∧ parity (lapIter u Parity.blank x) = 1 ∧
          visitTriple u ρ x = (1, 2, 0) ∧ SinglePass u v ρ x) ∧
        (∃ y : Cell, SinglePass u v ρ y ∧ ¬ CurveIncident u ⟨c, Side.south⟩ y)) ∨
      (k % 2 = 1 ∧ historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0 ∧
        historyParity Parity.blank blank_blockAligned u ⟨(c.1, c.2 + 1), Side.south⟩ = 0 ∧
        visitTriple u ρ c = (0, 0, 1) ∧
        (∀ t : Nat × Nat × Nat, (CurveRows u ρ ⟨c, Side.south⟩ t ↔ (t = (0, 0, 1) ∨ t = (0, 1, 2)))) ∧
        (∃ x : Cell, x ≠ c ∧ CurveIncident u ⟨c, Side.south⟩ x ∧ parity (lapIter u Parity.blank x) = 1 ∧
          visitTriple u ρ x = (0, 1, 2)) ∧
        (∀ y : Cell, SinglePass u v ρ y → ¬ CurveIncident u ⟨c, Side.south⟩ y) ∧
        (∃ y : Cell, returnMask u v y ∧ visitTriple u ρ y = (1, 2, 0))) := by
  obtain ⟨hqS, -, hcol, -, -, hN1, hN0, -⟩ := topRight_cell_facts u v ρ hu hv huv h hρ hgap c hc
  obtain ⟨-, hG1⟩ := topRight_curve_rows_by_last_pass_parity_of_gap_three u v ρ hu hv huv h hρ hgap c hc
  obtain ⟨e1, hset1, e0, hset0, -, -⟩ := hG1 k hk
  obtain ⟨-, -, -, -, -, x, hxc, hxI, hpx, hx1, hx0⟩ :=
    topRight_curve_witnesses_of_gap_three u v ρ hu hv huv h hρ hgap c hc
  obtain ⟨hG3a, hG3b⟩ := topRight_curve_contacts_and_mask_rows_of_gap_three u v ρ hu hv huv h hρ hgap c hc
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have hb := e1.mp hk0
    obtain ⟨-, hout, -, -⟩ := hG3a hb
    have hxS : SinglePass u v ρ x :=
      (support_curve_incident_contact_iff_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS x hxI).mpr
        ⟨hpx, hb⟩
    exact Or.inl ⟨hk0, hb, hcol.symm.trans hb, hN1.mpr hb, hset1.mp hb, ⟨x, hxc, hxI, hpx, hx1 hb, hxS⟩, hout⟩
  · have hb := e0.mp hk1
    obtain ⟨hno, -, -, h120⟩ := hG3b hb
    exact Or.inr ⟨hk1, hb, hcol.symm.trans hb, hN0.mpr hb, hset0.mp hb, ⟨x, hxc, hxI, hpx, hx0 hb⟩, hno, h120⟩

/-- **The pointwise P3 equivalences.** Under the hypotheses of `topRight_curve_contacts_of_gap_three`, with no
last-lap premise: the actual history label at `u` of the south side of the cell above `c` is 1 exactly when the curve
of the south side of `c` has no row (0, 1, 2), exactly when some contact is incident to that curve, exactly when some
cell incident to it is visited by the lap u + ρ, exactly when every incident cell with odd symbol at `u` is visited
exactly once by the lap u + ρ. -/
theorem topRight_north_history_one_iff_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    (historyParity Parity.blank blank_blockAligned u ⟨(c.1, c.2 + 1), Side.south⟩ = 1 ↔
        ¬ CurveRows u ρ ⟨c, Side.south⟩ (0, 1, 2)) ∧
      (¬ CurveRows u ρ ⟨c, Side.south⟩ (0, 1, 2) ↔
        ∃ y : Cell, CurveIncident u ⟨c, Side.south⟩ y ∧ SinglePass u v ρ y) ∧
      ((∃ y : Cell, CurveIncident u ⟨c, Side.south⟩ y ∧ SinglePass u v ρ y) ↔
        ∃ x : Cell, CurveIncident u ⟨c, Side.south⟩ x ∧ 0 < visitCount (lapIter (u + ρ) Parity.blank) x) ∧
      ((∃ x : Cell, CurveIncident u ⟨c, Side.south⟩ x ∧ 0 < visitCount (lapIter (u + ρ) Parity.blank) x) ↔
        ∀ x : Cell, CurveIncident u ⟨c, Side.south⟩ x → parity (lapIter u Parity.blank x) = 1 →
          visitCount (lapIter (u + ρ) Parity.blank) x = 1) := by
  obtain ⟨hqS, -, hcol, -, -, -, -, -⟩ := topRight_cell_facts u v ρ hu hv huv h hρ hgap c hc
  obtain ⟨c0, c1⟩ := support_curve_rows_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS
  obtain ⟨hC1, hC2⟩ := support_curve_history_one_iff_contact_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS
  obtain ⟨-, -, -, -, d₅, d₆⟩ := rows_distinct
  have ha : historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1 ↔
      ¬ CurveRows u ρ ⟨c, Side.south⟩ (0, 1, 2) := by
    constructor
    · intro hb hr
      rcases (c1 hb).2 _ hr with e | e
      · exact d₅ e
      · exact d₆ e
    · intro hn
      rcases parity_cases (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩) with hb | hb
      · exact absurd (c0 hb).1 hn
      · exact hb
  have hd : (∃ x : Cell, CurveIncident u ⟨c, Side.south⟩ x ∧ 0 < visitCount (lapIter (u + ρ) Parity.blank) x) ↔
      ∀ x : Cell, CurveIncident u ⟨c, Side.south⟩ x → parity (lapIter u Parity.blank x) = 1 →
        visitCount (lapIter (u + ρ) Parity.blank) x = 1 := by
    constructor
    · intro hex x hxI hpx
      have hb := hC2.mpr hex
      obtain ⟨-, -, -, r₁₁⟩ :=
        support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS x hxI
      have t := r₁₁.mp ⟨hpx, hb⟩
      rw [visitTriple_eq u ρ x] at t
      exact ((triple_eq_iff _ _ _ _ _ _).mp t).1
    · intro hall
      obtain ⟨x, s, hxs, hpx⟩ :=
        support_curve_has_odd_cell_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hqS
      have hxI : CurveIncident u ⟨c, Side.south⟩ x := (curveIncident_iff u ⟨c, Side.south⟩ x).mpr ⟨s, hxs⟩
      have h1 := hall x hxI hpx
      refine ⟨x, hxI, ?_⟩
      rw [h1]
      exact Nat.zero_lt_one
  rw [← hcol]
  exact ⟨ha, ha.symm.trans hC1, hC1.symm.trans hC2, hd⟩

/-- **The sharing forms.** Under the hypotheses of `topRight_curve_contacts_of_gap_three`: some contact is incident to
the curve of the south side of `c` exactly when some contact `y` in a row ≥ 0 has a side `b` with label difference 1
whose half-edge is connected to the south side of `c` in the tiling at `u`, and exactly when the south side of `c` lies
on the origin curve of the stage field at u + ρ + 1. -/
theorem topRight_sharing_forms_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    ((∃ y : Cell, CurveIncident u ⟨c, Side.south⟩ y ∧ SinglePass u v ρ y) ↔
        (∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
          (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩)) ∧
      ((∃ y : Cell, CurveIncident u ⟨c, Side.south⟩ y ∧ SinglePass u v ρ y) ↔
        OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩) := by
  have hqS := PlateauSouthSupportSide.topRight_cell_south_support_side u v hu hv huv h c hc
  obtain ⟨hup, -⟩ := topRight_curve_contacts_of_gap_three u v ρ hu hv huv h hρ hgap c hc
  have hshare : (∃ y : Cell, CurveIncident u ⟨c, Side.south⟩ y ∧ SinglePass u v ρ y) ↔
      (∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
        (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩) := by
    constructor
    · intro hex
      obtain ⟨y, hyI, hyS⟩ := hex
      obtain ⟨b, hb⟩ := (curveIncident_iff u ⟨c, Side.south⟩ y).mp hyI
      have hδ := (support_curve_label_and_history_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ ⟨y, b⟩
        hqS hb).1
      exact ⟨y, b, hyS, hup y hyS hyI, hδ, hb⟩
    · intro hex
      obtain ⟨y, b, hyS, -, -, hb⟩ := hex
      exact ⟨y, (curveIncident_iff u ⟨c, Side.south⟩ y).mpr ⟨b, hb⟩, hyS⟩
  exact ⟨hshare, hshare.trans
    (PlateauFirstContactVisitCount.topRight_cell_shares_iff_onGamma_succ u v ρ hu hv huv h hρ hgap c hc)⟩

/-- **The universal reduction of P3.** The statement that for all `u`, `v`, ρ and `c` with the common hypotheses and
the top-right conjunction the actual history label at `u` of the south side of the cell above `c` is 1 is equivalent to
the statement that for all `u`, `v`, ρ and `c` with the same hypotheses the curve of the south side of `c` in the tiling
at `u` has no row (0, 1, 2). Neither side is asserted. -/
theorem p3_iff_no_row_012_on_topRight_curve :
    ((∀ (u v ρ : Nat) (c : Cell), u % 2 = 1 → v % 2 = 1 → u < v → BlankReturnDataEq u v → FirstSinglePass u v ρ →
        v = u + ρ + 3 →
        (c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
          (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
          (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) →
        historyParity Parity.blank blank_blockAligned u ⟨(c.1, c.2 + 1), Side.south⟩ = 1) ↔
      (∀ (u v ρ : Nat) (c : Cell), u % 2 = 1 → v % 2 = 1 → u < v → BlankReturnDataEq u v →
        FirstSinglePass u v ρ → v = u + ρ + 3 →
        (c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
          (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
          (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) →
        ¬ CurveRows u ρ ⟨c, Side.south⟩ (0, 1, 2))) := by
  constructor
  · intro hP u v ρ c hu hv huv h hρ hgap hc
    exact (topRight_north_history_one_iff_of_gap_three u v ρ hu hv huv h hρ hgap c hc).1.mp
      (hP u v ρ c hu hv huv h hρ hgap hc)
  · intro hR u v ρ c hu hv huv h hρ hgap hc
    exact (topRight_north_history_one_iff_of_gap_three u v ρ hu hv huv h hρ hgap c hc).1.mpr
      (hR u v ρ c hu hv huv h hρ hgap hc)

#print axioms topRight_curve_contacts_of_gap_three
#print axioms topRight_curve_rows_by_last_pass_parity_of_gap_three
#print axioms topRight_curve_witnesses_of_gap_three
#print axioms topRight_curve_contacts_and_mask_rows_of_gap_three
#print axioms topRight_curve_alternatives_by_last_pass_of_gap_three
#print axioms topRight_north_history_one_iff_of_gap_three
#print axioms topRight_sharing_forms_of_gap_three
#print axioms p3_iff_no_row_012_on_topRight_curve

end TurmiteLean.Highways.PlateauSupportCurveRows
