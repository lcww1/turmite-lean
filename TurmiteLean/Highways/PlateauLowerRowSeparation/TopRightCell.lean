import TurmiteLean.Highways.PlateauFirstContact.Bounds
import TurmiteLean.Parity.SymmetricPair
import TurmiteLean.Parity.BoundedReturns
import TurmiteLean.Parity.NonRepetition

/-!
# Lower-row separation: the top-right footprint cell and support half-edges in rows ≤ −1 (new module)

New in the M2 milestone of 2026-12-06. It formalises the lower-row separation of Section 3 (items S1 to S3) of
`docs/m2_top_right_first_contact_shared_base_curve_audit.md`. It changes no existing module, definition or theorem
statement. It imports `TurmiteLean.Highways.PlateauFirstContact.Bounds`, `TurmiteLean.Parity.SymmetricPair`,
`TurmiteLean.Parity.BoundedReturns` and `TurmiteLean.Parity.NonRepetition`; the declarations of `Contact`, of the
plateau-separation shadow module and of `ReflectionReturns` that it uses are reached through these imports. It does
not import `TurmiteLean.Highways.PlateauTopRightCell.FirstContact`: neither theorem below uses a declaration of that
module.

**Setting.** For return indices `u` and `v` of the blank start write t(r) for
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport r`; F for `walkFootprint Parity.blank (t u) (t v)`,
the HALF-OPEN walk footprint, the head cells of the actual walk at the times t u, …, t v − 1; T_u for
`tiling (lapIter u Parity.blank)`, the tiling of the stage field at `u`; and δ for `labelDifference u v`, the sum of
the actual history labels at the returns `u` and `v`. A cell `c` is top-right in F when `c ∈ F`, `d.2 ≤ c.2` for
every `d ∈ F` (the row maximum) and `d.1 ≤ c.1` for every `d ∈ F` with `d.2 = c.2`. A support half-edge of a cell
`y` is a half-edge `⟨y, b⟩` with `δ ⟨y, b⟩ = 1`. `AboveLine p` is `0 ≤ p.cell.2`.

**What is proved.**
* `topRight_cell_not_connected_lower_support`, the lower-row separation: if `u % 2 = 1`, `v % 2 = 1`, `u < v` and
  `BlankReturnDataEq u v`, then for every cell `c` that is top-right in F, every cell `y` with `y.2 ≤ -1`, every
  side `b` with `labelDifference u v ⟨y, b⟩ = 1` and every side `s`,
  `¬ (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, s⟩ ⟨y, b⟩`. The cell `c` is prescribed, with its
  top-right hypothesis, before `y`, `b` and `s`. The row −1 is included in `y.2 ≤ -1`, and no hypothesis is placed on
  the row of `c`, so a top-right cell in the row 0 is included.
* `singlePass_support_side`: for all `u`, `v`, `ρ` and every cell `y` with `SinglePass u v ρ y` there is a side `b`
  with `labelDifference u v ⟨y, b⟩ = 1`. The mask conjunct of `SinglePass` is, by the definitions of `returnMask`
  and `changeMask`, the inequality of δ at the two entry sides `(entryPair (oddColour y)).1` and
  `(entryPair (oddColour y)).2` of `y`, and of two different parities one is 1 (`parity_eq_one_of_ne`).

**Hypotheses.** The first theorem has exactly the hypotheses `u % 2 = 1`, `v % 2 = 1`, `u < v`,
`BlankReturnDataEq u v`, the top-right conjunction for `c`, `y.2 ≤ -1` and `labelDifference u v ⟨y, b⟩ = 1`. It
has no offset ρ, no `FirstSinglePass u v ρ`, no `SinglePass u v ρ y`, no bound `4 ≤ ρ`, no failed-slide hypothesis
`¬ BlankReturnDataEq (u + 2) (v + 2)` and no hypothesis on a side of `c`: it holds uniformly in ρ, ρ = 4 included.
Its proof uses only the row-maximum conjunct `∀ d ∈ F, d.2 ≤ c.2` of the top-right hypothesis; the conjuncts
`c ∈ F` and `∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1` are carried by the statement and not used. The second theorem has the
one hypothesis `SinglePass u v ρ y` and none on `u`, `v` or ρ.

**How (the commission's route, in its order).** (a) The fourth conjunct of `blank_returns_classification`, with its
three hypotheses obtained from `BlankReturnDataEq u v` by `blankReturnDataEq_iff`, makes δ vanish at every
half-edge whose T_u component meets the mirror line; at `⟨y, b⟩`, where δ is 1 (`parity_one_ne_zero`), it gives
`¬ MeetsLine (tiling (lapIter u Parity.blank)) ⟨y, b⟩` (`not_meetsLine_of_labelDifference_eq_one`).
(b) `aboveLine_iff_of_connected_not_meetsLine`, applied to the connection oriented from `⟨y, b⟩` to `⟨c, s⟩` (the
symmetry `connected_symm` of the curve graph turns the hypothesis round), gives
`AboveLine ⟨c, s⟩ ↔ AboveLine ⟨y, b⟩`. (c) The cell (0, 0) lies in F (`origin_mem_walkFootprint`): t u < t v
(`returnTime_lt_of_lt`), so the head cell at the time t u lies in F (`cell_mem_walkFootprint`), and that cell is
(0, 0) (`atOrigin_W_returnTime`). (d) The row maximum at (0, 0) gives `0 ≤ c.2`. (e) By (b), `0 ≤ y.2`, against
`y.2 ≤ -1`. No identification of the support arc of `c` is used.

**The contract.** For odd `u < v` with `BlankReturnDataEq u v` and `FirstSinglePass u v ρ`, the existing public
theorem `topRight_cell_ne_first_contact` (module `TurmiteLean.Highways.PlateauTopRightCell.FirstContact`) gives one
cell `c`, chosen by its existential before any `y`, with the top-right conjunction for `c`,
`departureCount Parity.blank (t u) (t v - t u) c = 1` and `c ≠ y` for every `y` with `SinglePass u v ρ y`. The
first theorem here, applied to that same `c` and its top-right conjunction, gives for every `y` with
`SinglePass u v ρ y` and `y.2 ≤ -1`, every side `b` with `labelDifference u v ⟨y, b⟩ = 1` and every side `s`,
`¬ (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, s⟩ ⟨y, b⟩`; it does not need `SinglePass u v ρ y` for
this. Together the two theorems give the four conjuncts of the commission's contract for one cell, chosen once,
before `y`, `b` and `s`. The second theorem makes the quantifier over `b` inhabited at every first-contact cell.

**Inherited, not reproved.** `blank_returns_classification` (`ReflectionReturns`); `BlankReturnDataEq` and
`blankReturnDataEq_iff` (`ReturnDataBridge`); `labelDifference` and `returnMask` (plateau-separation shadow module);
`changeMask` (`AdmissibleChange`); `SinglePass` (`Contact`); `parity_eq_one_of_ne` and `parity_one_ne_zero`
(`Bounds`); `MeetsLine` (`AxisIncidence`); `AboveLine` (`AxisEdges`); `aboveLine_iff_of_connected_not_meetsLine`
(`SymmetricPair`); `curveGraph` and `CurveConnected` (`TilingConnectivity`); `connected_symm` (`AlternatingGraph`);
`walkFootprint` and `cell_mem_walkFootprint` (`NonRepetition`); `returnTime` and `atOrigin_W_returnTime`
(`Returns`); `AtOrigin` (`Walker`); `returnTime_lt_of_lt` (`BoundedReturns`); and, reached through the imports,
`W`, `blank`, `blank_blockAligned`, `BlockAligned.finiteRotorSupport`, `lapIter`, `tiling`, `historyParity`,
`entryPair` and `oddColour`.

**The first theorem is CONDITIONAL** on its hypotheses. This module does not assert that a pair of returns with
these hypotheses exists, nor that none exists. Every helper is private.

**Still open, and outside this module.** Nothing here states anything about a first-contact cell in a row ≥ 0,
about a shared curve, about the support arc of `c`, about a lap after `u + ρ`, about base anchors, terminal pairs,
the selected offset-3 companion cell or reachability. The commission's shared-curve corollary (its section 2, the
equality case v = u + ρ + 2) is not formalised here. Offsets are added to the variable indices only; no stage is
evaluated at a concrete index.
-/

namespace TurmiteLean.Highways.PlateauLowerRowSeparation
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Step (a): a half-edge with label difference 1 lies on a T_u component that does not meet the mirror line. -/
private theorem not_meetsLine_of_labelDifference_eq_one (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) :
    ¬ MeetsLine (tiling (lapIter u Parity.blank)) q := by
  intro hm
  obtain ⟨hV, hrot, hrec⟩ := (blankReturnDataEq_iff u v).mp h
  have hz : labelDifference u v q = 0 := (blank_returns_classification u v hu hv hV hrot hrec).2.2.2.1 q hm
  exact parity_one_ne_zero (hq.symm.trans hz)

/-- Step (c): the origin cell (0, 0) lies in the half-open footprint of the times t u, …, t v − 1 when `u < v`. -/
private theorem origin_mem_walkFootprint (u v : Nat) (huv : u < v) :
    ((0, 0) : Cell) ∈ walkFootprint Parity.blank
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) := by
  have hlt : returnTime Parity.blank blank_blockAligned.finiteRotorSupport u <
      returnTime Parity.blank blank_blockAligned.finiteRotorSupport v :=
    returnTime_lt_of_lt Parity.blank blank_blockAligned.finiteRotorSupport huv
  have hmem := cell_mem_walkFootprint Parity.blank
    (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
    (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)
    (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) (Nat.le_refl _) hlt
  have hcell := (atOrigin_W_returnTime Parity.blank blank_blockAligned u).1
  rewrite [hcell] at hmem
  exact hmem

/-- **Lower-row separation.** For odd return indices `u < v` of the blank start with equal return data, let `c` be a
top-right cell of the half-open walk footprint of the times t u, …, t v − 1, where t r is
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport r`. Then for every cell `y` in a row ≤ −1, every side
`b` of `y` with `labelDifference u v ⟨y, b⟩ = 1` and every side `s` of `c`, the half-edges `⟨c, s⟩` and `⟨y, b⟩` are
not curve-connected in the tiling of the stage field at `u`. No offset ρ, no single-pass, first-single-pass or
failed-slide hypothesis and no hypothesis on a side of `c` is assumed; the proof uses only the row-maximum conjunct
of the top-right hypothesis. -/
theorem topRight_cell_not_connected_lower_support (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1))
    (y : Cell) (hy : y.2 ≤ -1) (b : Side) (hb : labelDifference u v ⟨y, b⟩ = 1) (s : Side) :
    ¬ (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, s⟩ ⟨y, b⟩ := by
  intro hconn
  -- (a) the component of the support half-edge `⟨y, b⟩` in the tiling at `u` does not meet the mirror line
  have hnm : ¬ MeetsLine (tiling (lapIter u Parity.blank)) ⟨y, b⟩ :=
    not_meetsLine_of_labelDifference_eq_one u v hu hv h ⟨y, b⟩ hb
  -- (b) the half-plane is kept along the connection, oriented from `⟨y, b⟩` to `⟨c, s⟩`
  have hside : AboveLine ⟨c, s⟩ ↔ AboveLine ⟨y, b⟩ :=
    aboveLine_iff_of_connected_not_meetsLine (tiling (lapIter u Parity.blank))
      ((tiling (lapIter u Parity.blank)).curveGraph.connected_symm hconn) hnm
  -- (c) the origin cell (0, 0) lies in the footprint
  have horigin := origin_mem_walkFootprint u v huv
  -- (d) the row maximum, read at (0, 0), gives `0 ≤ c.2`
  have hrow : (0 : Int) ≤ c.2 := hc.2.1 (0, 0) horigin
  -- (e) by (b), `0 ≤ y.2`, against `y.2 ≤ -1`
  have hy0 : (0 : Int) ≤ y.2 := hside.mp hrow
  omega

/-- **A first-contact cell has a support side.** For every cell `y` with `SinglePass u v ρ y` some side `b` of `y`
has `labelDifference u v ⟨y, b⟩ = 1`: the mask conjunct of `SinglePass` says that the label differences at the two
entry sides of `y` differ, and of two different parities one is 1. No hypothesis is placed on `u`, `v` or ρ. -/
theorem singlePass_support_side (u v ρ : Nat) (y : Cell) (hy : SinglePass u v ρ y) :
    ∃ b : Side, labelDifference u v ⟨y, b⟩ = 1 := by
  have hne : labelDifference u v ⟨y, (entryPair (oddColour y)).1⟩ ≠
      labelDifference u v ⟨y, (entryPair (oddColour y)).2⟩ := hy.1
  rcases parity_eq_one_of_ne _ _ hne with e | e
  · exact ⟨_, e⟩
  · exact ⟨_, e⟩

#print axioms topRight_cell_not_connected_lower_support
#print axioms singlePass_support_side

end TurmiteLean.Highways.PlateauLowerRowSeparation
