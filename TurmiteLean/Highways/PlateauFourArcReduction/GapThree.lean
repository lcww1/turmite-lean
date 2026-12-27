import TurmiteLean.Highways.PlateauFourArcReduction.FourArcLoop
import TurmiteLean.Highways.PlateauSupportCurveRows.Chronology
import TurmiteLean.Highways.PlateauSupportCurveRows.MandatoryRows

/-!
# The four-arc reduction at gap three: an all-odd support curve is a four-arc loop, with its block, symbols, passes, tiles and components, and the reduction of question (E) (new module)

New in the M2 milestone of 2026-12-16 on the four-arc reduction at gap three. It derives Proposition A of the paper
audit `docs/m2_all_odd_support_curve_four_arc_audit.md` ([2.14], paper reasoning until this module) for the actual
blank walk from the accepted, kernel-checked facts cited in its paragraphs [2.1] to [2.5]. It imports the sibling module
`TurmiteLean.Highways.PlateauFourArcReduction.FourArcLoop` and the accepted modules
`TurmiteLean.Highways.PlateauSupportCurveRows.Chronology` and
`TurmiteLean.Highways.PlateauSupportCurveRows.MandatoryRows` (`Incidence` comes through them); it changes no existing
module.

**Setting.** As in `PlateauSupportCurveRows`: σ_m is `lapIter m Parity.blank`, T_m its tiling, h_m(p) the actual
history label `historyParity Parity.blank blank_blockAligned m p`, δ is `labelDifference u v`, M is `returnMask u v`,
n_m(x) is `visitCount (lapIter m Parity.blank) x` and p(x) is `parity (lapIter u Parity.blank x)`, the parity of the
symbol at u, kept apart from the checkerboard colour `oddColour` and from history labels. H is u % 2 = 1, v % 2 = 1,
u < v, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ` and v = u + ρ + 3, for arbitrary u, v and ρ: every admissible
ρ and both slide outcomes (nothing about `BlankReturnDataEq (u + 2) (v + 2)`). For q with δ q = 1, K is the curve of q
in T_u, a fixed set of half-edges; b is h_u(q), j is `carryingLap u ρ q` and ℓ is j - 1. The all-odd premise O(q):
every cell x with `CurveIncident u q x` has p(x) = 1.

**What is proved.**
* `carryingLap_pred_of_gap_three` (D0), from v = u + ρ + 3 alone: ℓ + 1 = j and u ≤ ℓ < j < v; for b = 1 the laps
  (ℓ, j, j + 1) are (u + ρ, u + ρ + 1, u + ρ + 2), for b = 0 they are (u + ρ + 1, u + ρ + 2, v).
* `all_odd_support_curve_is_four_arc_loop_of_gap_three` (D1): under H, δ q = 1 and O(q) some cell c has K equal to
  `FourArcLoop c`, the incident cells exactly `FourArcBlock c`, T_u neSw on c and c + (1,1) and nwSe on c + (1,0) and
  c + (0,1), and every block cell in M (no identification of the block with the whole mask). The caller supplies
  neither a corner nor a second curve.
* `all_odd_four_arc_block_symbols` (D2), for any c with K = `FourArcLoop c` and O(q), without H: if c.1 + c.2 is even,
  every block cell has rotor left and symbol 1 at u; if odd, rotor right and symbol 3.
* For every c with K = `FourArcLoop c` under H and δ q = 1 (D1 gives one under O(q); without O(q) none is asserted):
  `all_odd_four_arc_block_passes_of_gap_three` (D3, with O(q): every block cell has the row (1,2,0) if b = 1 and
  (0,1,2) if b = 0, one pass and an exchange on ℓ, whose sides on Γ_ℓ are exactly the two sides off the loop, two
  passes and an exchange on j); `all_odd_four_arc_block_tiles_of_gap_three` (D4, with O(q): the block tiles agree
  with T_u at ℓ, are switched at j and restored at j + 1); `four_arc_loop_components_of_gap_three` (D5, without O(q):
  the curve of q is the loop at ℓ and at j + 1, also when j + 1 = v, and the whole loop lies on Γ_j).
* Without O(q), under H and δ q = 1 and if no c gives K = `FourArcLoop c`:
  `support_curve_has_even_cell_of_not_four_arc_loop_of_gap_three` (E1) gives an incident cell with p = 0, and
  `support_curve_rows_exact_of_not_four_arc_loop_of_gap_three` (E2) gives the rows of K exactly: (0,1,0) and (1,2,0)
  for b = 1, (0,0,1) and (0,1,2) for b = 0, each occurring and no other.

**How.** D1 applies `curve_is_four_arc_loop_of_complement_on_one_curve` with T = T_u, T′ = T_ℓ and g = `axisEdge`:
htwo is the last conjunct of `support_curve_incident_cell_of_gap_three`; hdisj is
`support_curve_onGamma_iff_carryingLap_of_gap_three` at m = ℓ, which differs from j; hrest is the side clause of
`support_curve_incident_cell_passes_of_gap_three` at m = ℓ (ℓ + 1 = j by D0), with p = 1 from O(q) and δ = 0 off K
from the two values of `Fin 2`; then C1, C2 and the mask conjunct. D2 reads each block tile through `tiling_apply`
and the checkerboard table backwards (`rotor_tables`), then the symbol from rotor and parity (`symbol_of_odd_rotor`).
D3 to D5 specialise `support_curve_incident_cell_rows_of_gap_three`, `support_curve_incident_cell_passes_of_gap_three`,
`support_curve_incident_cell_tiles_of_gap_three`, `support_curve_component_of_gap_three` and
`support_curve_onGamma_iff_carryingLap_of_gap_three` at the indices of D0. E1 is the contrapositive of D1 (a classical
case split); E2 joins E1 to `support_curve_incident_cell_rows_of_gap_three` and `support_curve_rows_of_gap_three`.

**Inherited, not reproved.** Besides the theorems named above: `CurveIncident`, `curveIncident_iff`, `visitTriple`,
`visitTriple_eq`, `CurveRows` and `curveRows_iff` (`PlateauSupportCurveRows.Incidence`); `carryingLap` and
`carryingLap_cases` (`PlateauSupportCurveRows.Chronology`); `parity`, `rotorOf`, `tiling`, `tiling_apply` and
`parity_cases` (`Parity.Symbols`); `Tile.ofRotor` and `oddColour` (`TruchetTiles`); `OnGamma`, `visitCount` and
`Exchanged` (`Parity.Lap`); `axisEdge`, `historyParity`, `labelDifference`, `returnMask`, `lapIter`, `blank`,
`blank_blockAligned`, `BlankReturnDataEq` and `FirstSinglePass` (`Parity`, `PlateauSeparation`, `PlateauFirstContact`);
from Lean's core library `decide_eq_true`, `decide_eq_false` and `Classical.byContradiction`, with `omega` for the
index and colour arithmetic and `decide` for the two tables.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists; it does not claim that every support curve has an even cell, says nothing
about the parities of the cells of a four-arc loop beyond its hypotheses, and says nothing about P3. No lap, field,
visit count, label, tiling or curve is evaluated at a concrete index. Question (E) itself stays open.
-/

namespace TurmiteLean.Highways.PlateauFourArcReduction
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSupportCurveRows

/-- **The laps ℓ = j - 1, j and j + 1 at gap three.** For v = u + ρ + 3 and any half-edge `q`, with j the carrying
lap of `q`: j - 1 + 1 = j and u ≤ j - 1 < j < v; when the actual history label of `q` at `u` is 1, the laps j - 1, j
and j + 1 are u + ρ, u + ρ + 1 and u + ρ + 2; when it is 0, they are u + ρ + 1, u + ρ + 2 and v. -/
theorem carryingLap_pred_of_gap_three (u v ρ : Nat) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge) :
    (carryingLap u ρ q - 1 + 1 = carryingLap u ρ q ∧ u ≤ carryingLap u ρ q - 1 ∧
        carryingLap u ρ q - 1 < carryingLap u ρ q ∧ carryingLap u ρ q < v) ∧
      (historyParity Parity.blank blank_blockAligned u q = 1 →
        carryingLap u ρ q - 1 = u + ρ ∧ carryingLap u ρ q = u + ρ + 1 ∧ carryingLap u ρ q + 1 = u + ρ + 2) ∧
      (historyParity Parity.blank blank_blockAligned u q = 0 →
        carryingLap u ρ q - 1 = u + ρ + 1 ∧ carryingLap u ρ q = u + ρ + 2 ∧ carryingLap u ρ q + 1 = v) := by
  rcases carryingLap_cases u ρ q with ⟨hb, hj⟩ | ⟨hb, hj⟩
  · rw [hj]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun _ => ⟨by omega, rfl, by omega⟩, fun h0 => ?_⟩
    exact absurd (hb.symm.trans h0) (by decide)
  · rw [hj]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun h1 => ?_, fun _ => ⟨by omega, rfl, by omega⟩⟩
    exact absurd (hb.symm.trans h1) (by decide)

/-- **An all-odd support curve at gap three is a four-arc loop (Proposition A).** For odd return indices `u < v` of
the blank start with equal return data, least single-pass offset ρ and v = u + ρ + 3, and a half-edge `q` with label
difference 1 whose incident cells all have odd symbol at `u`: there is a cell `c` such that the curve of `q` in the
tiling at `u` is exactly the four-arc loop about the north-east corner of `c`, the cells incident to that curve are
exactly the four cells of the block at that corner, the tiling at `u` is neSw on `c` and on the cell north-east of
`c` and nwSe on the cells east and north of `c`, and every block cell lies in the return mask. -/
theorem all_odd_support_curve_is_four_arc_loop_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) :
    ∃ c : Cell, (∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) ∧
      (∀ x : Cell, CurveIncident u q x ↔ FourArcBlock c x) ∧
      (tiling (lapIter u Parity.blank) c = .neSw ∧ tiling (lapIter u Parity.blank) (c.1 + 1, c.2 + 1) = .neSw ∧
        tiling (lapIter u Parity.blank) (c.1 + 1, c.2) = .nwSe ∧
        tiling (lapIter u Parity.blank) (c.1, c.2 + 1) = .nwSe) ∧
      (∀ x : Cell, FourArcBlock c x → returnMask u v x) := by
  obtain ⟨⟨hℓj, huℓ, hℓlt, hjv⟩, -, -⟩ := carryingLap_pred_of_gap_three u v ρ hgap q
  have htwo : ∀ x : Cell, (∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected q ⟨x, s⟩) →
      ∃ s : Side, ∀ s' : Side, ((tiling (lapIter u Parity.blank)).CurveConnected q ⟨x, s'⟩ ↔
        (s' = s ∨ s' = (tiling (lapIter u Parity.blank) x).mate s)) := by
    intro x hx
    obtain ⟨-, -, s, -, -, hs⟩ := support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq x
      ((curveIncident_iff u q x).mpr hx)
    exact ⟨s, hs⟩
  have hdisj : ∀ z : LatticeHalfEdge,
      (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)).CurveConnected axisEdge z →
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q z := by
    intro z hz hzK
    have e := (support_curve_onGamma_iff_carryingLap_of_gap_three u v ρ hu hv huv h hρ hgap q hq z hzK
      (carryingLap u ρ q - 1) huℓ (by omega)).mp hz
    omega
  have hrest : ∀ x : Cell, ∀ s : Side,
      (∃ s₀ : Side, (tiling (lapIter u Parity.blank)).CurveConnected q ⟨x, s₀⟩) →
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q ⟨x, s⟩ →
      (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)).CurveConnected axisEdge ⟨x, s⟩ := by
    intro x s hx hs
    have hxI : CurveIncident u q x := (curveIncident_iff u q x).mpr hx
    have hK := (support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hxI).2.1 s
    obtain ⟨hpass, -, -⟩ := support_curve_incident_cell_passes_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hxI
    have hside := (hpass (carryingLap u ρ q - 1) hℓj).2.2 s
    have hδ : labelDifference u v ⟨x, s⟩ = 0 := by
      rcases parity_cases (labelDifference u v ⟨x, s⟩) with h0 | h1
      · exact h0
      · exact absurd (hK.mpr h1) hs
    exact hside.mpr ⟨hodd x hxI, hδ⟩
  obtain ⟨c, hc⟩ := curve_is_four_arc_loop_of_complement_on_one_curve (tiling (lapIter u Parity.blank))
    (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) q axisEdge htwo hdisj hrest
  have hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z :=
    fun z => (hc z).trans (fourArcLoop_iff c z).symm
  have hI : ∀ x : Cell, CurveIncident u q x ↔ FourArcBlock c x := fun x =>
    (curveIncident_iff u q x).trans (incident_cells_of_four_arc_loop _ q c hK x)
  refine ⟨c, hK, hI, tiles_of_four_arc_loop _ q c hK, fun x hx => ?_⟩
  exact (support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq x ((hI x).mpr hx)).1

/-- The checkerboard table read backwards: the rotor from the tile and the colour (a table over rotors). -/
private theorem rotor_tables (r : Rotor) :
    (Tile.ofRotor false r = .neSw → r = .left) ∧ (Tile.ofRotor true r = .neSw → r = .right) ∧
      (Tile.ofRotor false r = .nwSe → r = .right) ∧ (Tile.ofRotor true r = .nwSe → r = .left) := by
  cases r <;> decide

/-- An odd symbol with rotor left is 1 and an odd symbol with rotor right is 3 (a table over the four symbols). -/
private theorem symbol_of_odd_rotor (a : Symbol) (hp : parity a = 1) :
    (rotorOf a = .left → a = 1) ∧ (rotorOf a = .right → a = 3) := by
  revert a hp
  decide

/-- **The uniform symbol of an all-odd four-arc block.** If the curve of `q` in the tiling at `u` is exactly the
four-arc loop about the north-east corner of `c` and every cell incident to it has odd symbol at `u`, then: when
c.1 + c.2 is even, each of the four block cells has rotor left and symbol 1 at `u`; when c.1 + c.2 is odd, each has
rotor right and symbol 3 at `u`. The checkerboard colour, the symbol parity and the history label are separate
notions; the colour enters only through the tile table. -/
theorem all_odd_four_arc_block_symbols (u : Nat) (q : LatticeHalfEdge) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) :
    ((c.1 + c.2) % 2 = 0 → ∀ x : Cell, FourArcBlock c x →
        rotorOf (lapIter u Parity.blank x) = .left ∧ lapIter u Parity.blank x = 1) ∧
      ((c.1 + c.2) % 2 = 1 → ∀ x : Cell, FourArcBlock c x →
        rotorOf (lapIter u Parity.blank x) = .right ∧ lapIter u Parity.blank x = 3) := by
  have hp : ∀ x : Cell, FourArcBlock c x → parity (lapIter u Parity.blank x) = 1 := fun x hx =>
    hodd x ((curveIncident_iff u q x).mpr ((incident_cells_of_four_arc_loop _ q c hK x).mpr hx))
  obtain ⟨t₀, t₃, t₁, t₂⟩ := tiles_of_four_arc_loop _ q c hK
  have hrot : ∀ (x : Cell) (b : Bool) (t : Tile), tiling (lapIter u Parity.blank) x = t → oddColour x = b →
      Tile.ofRotor b (rotorOf (lapIter u Parity.blank x)) = t := by
    intro x b t ht hb
    rw [← hb, ← ht]
    exact (tiling_apply _ x).symm
  constructor
  · intro he x hx
    have k₀ : oddColour c = false := decide_eq_false (show ¬ ((c.1 + c.2) % 2 = 1) by omega)
    have k₁ : oddColour (c.1 + 1, c.2) = true := decide_eq_true (show (c.1 + 1 + c.2) % 2 = 1 by omega)
    have k₂ : oddColour (c.1, c.2 + 1) = true := decide_eq_true (show (c.1 + (c.2 + 1)) % 2 = 1 by omega)
    have k₃ : oddColour (c.1 + 1, c.2 + 1) = false :=
      decide_eq_false (show ¬ ((c.1 + 1 + (c.2 + 1)) % 2 = 1) by omega)
    have hr : rotorOf (lapIter u Parity.blank x) = .left := by
      rcases hx with e | e | e | e <;> rw [e]
      · exact (rotor_tables _).1 (hrot _ _ _ t₀ k₀)
      · exact (rotor_tables _).2.2.2 (hrot _ _ _ t₁ k₁)
      · exact (rotor_tables _).2.2.2 (hrot _ _ _ t₂ k₂)
      · exact (rotor_tables _).1 (hrot _ _ _ t₃ k₃)
    exact ⟨hr, (symbol_of_odd_rotor _ (hp x hx)).1 hr⟩
  · intro ho x hx
    have k₀ : oddColour c = true := decide_eq_true (show (c.1 + c.2) % 2 = 1 by omega)
    have k₁ : oddColour (c.1 + 1, c.2) = false := decide_eq_false (show ¬ ((c.1 + 1 + c.2) % 2 = 1) by omega)
    have k₂ : oddColour (c.1, c.2 + 1) = false := decide_eq_false (show ¬ ((c.1 + (c.2 + 1)) % 2 = 1) by omega)
    have k₃ : oddColour (c.1 + 1, c.2 + 1) = true := decide_eq_true (show (c.1 + 1 + (c.2 + 1)) % 2 = 1 by omega)
    have hr : rotorOf (lapIter u Parity.blank x) = .right := by
      rcases hx with e | e | e | e <;> rw [e]
      · exact (rotor_tables _).2.1 (hrot _ _ _ t₀ k₀)
      · exact (rotor_tables _).2.2.1 (hrot _ _ _ t₁ k₁)
      · exact (rotor_tables _).2.2.1 (hrot _ _ _ t₂ k₂)
      · exact (rotor_tables _).2.1 (hrot _ _ _ t₃ k₃)
    exact ⟨hr, (symbol_of_odd_rotor _ (hp x hx)).2 hr⟩

/-- **The passes and exchanges of an all-odd four-arc block on the laps ℓ = j - 1 and j.** Under the hypotheses of
`all_odd_support_curve_is_four_arc_loop_of_gap_three`, for every cell `c` such that the curve of `q` in the tiling at
`u` is exactly the four-arc loop about the north-east corner of `c`, and every cell `x` of its block: the visit-count
triple of `x` is (1, 2, 0) when the actual history label of `q` at `u` is 1 and (0, 1, 2) when it is 0; the lap j - 1
passes `x` once and exchanges it, and carries a side of `x` exactly when that side is off the loop; the lap j passes
`x` twice and exchanges it. -/
theorem all_odd_four_arc_block_passes_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z)
    (x : Cell) (hx : FourArcBlock c x) :
    (historyParity Parity.blank blank_blockAligned u q = 1 → visitTriple u ρ x = (1, 2, 0)) ∧
      (historyParity Parity.blank blank_blockAligned u q = 0 → visitTriple u ρ x = (0, 1, 2)) ∧
      (visitCount (lapIter (carryingLap u ρ q - 1) Parity.blank) x = 1 ∧
        Exchanged (lapIter (carryingLap u ρ q - 1) Parity.blank) x ∧
        ∀ s : Side, (OnGamma (lapIter (carryingLap u ρ q - 1) Parity.blank) ⟨x, s⟩ ↔ ¬ FourArcLoop c ⟨x, s⟩)) ∧
      (visitCount (lapIter (carryingLap u ρ q) Parity.blank) x = 2 ∧
        Exchanged (lapIter (carryingLap u ρ q) Parity.blank) x) := by
  obtain ⟨⟨hℓj, -, -, -⟩, -, -⟩ := carryingLap_pred_of_gap_three u v ρ hgap q
  have hxI : CurveIncident u q x :=
    (curveIncident_iff u q x).mpr ((incident_cells_of_four_arc_loop _ q c hK x).mpr hx)
  have hp := hodd x hxI
  obtain ⟨-, -, r₁₀, r₁₁⟩ := support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hxI
  obtain ⟨hpass, hcount, hexch⟩ :=
    support_curve_incident_cell_passes_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hxI
  obtain ⟨hn, he, hs⟩ := hpass (carryingLap u ρ q - 1) hℓj
  have hKx := (support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hxI).2.1
  refine ⟨fun hb => r₁₁.mp ⟨hp, hb⟩, fun hb => r₁₀.mp ⟨hp, hb⟩, ⟨?_, he.mpr hp, fun s => ?_⟩, ?_, hexch.mpr hp⟩
  · rw [hn, hp]
    rfl
  · rw [hs s, ← hK, hKx s]
    constructor
    · intro hc hδ
      exact absurd (hc.2.symm.trans hδ) (by decide)
    · intro hnd
      refine ⟨hp, ?_⟩
      rcases parity_cases (labelDifference u v ⟨x, s⟩) with h0 | h1
      · exact h0
      · exact absurd h1 hnd
  · rw [hcount, hp]
    rfl

/-- **The tiles of an all-odd four-arc block on the laps ℓ = j - 1, j and j + 1.** Under the hypotheses of
`all_odd_four_arc_block_passes_of_gap_three`, every cell of the block has, in the tiling of the stage field at j - 1,
its tile at `u`; at j the switched tile; and at j + 1 again its tile at `u` (j + 1 is v when the actual history label
of `q` at `u` is 0). -/
theorem all_odd_four_arc_block_tiles_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z)
    (x : Cell) (hx : FourArcBlock c x) :
    tiling (lapIter (carryingLap u ρ q - 1) Parity.blank) x = tiling (lapIter u Parity.blank) x ∧
      tiling (lapIter (carryingLap u ρ q) Parity.blank) x = (tiling (lapIter u Parity.blank) x).switch ∧
      tiling (lapIter (carryingLap u ρ q + 1) Parity.blank) x = tiling (lapIter u Parity.blank) x := by
  obtain ⟨⟨hℓj, huℓ, hℓlt, hjv⟩, -, -⟩ := carryingLap_pred_of_gap_three u v ρ hgap q
  have hxI : CurveIncident u q x :=
    (curveIncident_iff u q x).mpr ((incident_cells_of_four_arc_loop _ q c hK x).mpr hx)
  obtain ⟨hk, hs₁, -⟩ := support_curve_incident_cell_tiles_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hxI
  exact ⟨hk _ huℓ (by omega) (by omega), hs₁ (hodd x hxI), hk _ (by omega) (by omega) (by omega)⟩

/-- **The curve of `q` on the laps ℓ = j - 1, j and j + 1 for a four-arc loop.** Under the common hypotheses at gap
three and δ q = 1, for every cell `c` such that the curve of `q` in the tiling at `u` is exactly the four-arc loop
about the north-east corner of `c`: in the tiling at j - 1 and in the tiling at j + 1 (also when j + 1 = v) the curve
of `q` is exactly that loop, and every half-edge of the loop lies on the origin curve of the lap j. No parity of the
incident cells is assumed. -/
theorem four_arc_loop_components_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) :
    (∀ z : LatticeHalfEdge,
        (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) ∧
      (∀ z : LatticeHalfEdge, FourArcLoop c z → OnGamma (lapIter (carryingLap u ρ q) Parity.blank) z) ∧
      (∀ z : LatticeHalfEdge,
        (tiling (lapIter (carryingLap u ρ q + 1) Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) := by
  obtain ⟨⟨hℓj, huℓ, hℓlt, hjv⟩, -, -⟩ := carryingLap_pred_of_gap_three u v ρ hgap q
  obtain ⟨hcomp, -, -, -⟩ := support_curve_component_of_gap_three u v ρ hu hv huv h hρ hgap q hq
  refine ⟨fun z => (hcomp _ huℓ (by omega) (by omega) z).trans (hK z), fun z hz => ?_,
    fun z => (hcomp _ (by omega) (by omega) (by omega) z).trans (hK z)⟩
  exact (support_curve_onGamma_iff_carryingLap_of_gap_three u v ρ hu hv huv h hρ hgap q hq z ((hK z).mpr hz)
    (carryingLap u ρ q) (by omega) hjv).mpr rfl

/-- **A support curve that is not a four-arc loop has an even cell.** Under the common hypotheses at gap three, for a
half-edge `q` with label difference 1: if no cell `c` makes the curve of `q` in the tiling at `u` exactly the four-arc
loop about the north-east corner of `c`, then some cell incident to that curve has even symbol at `u`. -/
theorem support_curve_has_even_cell_of_not_four_arc_loop_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1)
    (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ)
    (hgap : v = u + ρ + 3) (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hno : ¬ ∃ c : Cell, ∀ z : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) :
    ∃ x : Cell, CurveIncident u q x ∧ parity (lapIter u Parity.blank x) = 0 := by
  refine Classical.byContradiction fun hne => hno ?_
  have hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1 := by
    intro x hx
    rcases parity_cases (parity (lapIter u Parity.blank x)) with h0 | h1
    · exact absurd ⟨x, hx, h0⟩ hne
    · exact h1
  obtain ⟨c, hK, -⟩ := all_odd_support_curve_is_four_arc_loop_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd
  exact ⟨c, hK⟩

/-- **The rows of a support curve that is not a four-arc loop.** Under the hypotheses of
`support_curve_has_even_cell_of_not_four_arc_loop_of_gap_three`, the rows of the curve of `q` (the visit-count
triples of its incident cells on the laps u + ρ, u + ρ + 1 and u + ρ + 2) are exactly (0, 1, 0) and (1, 2, 0) when
the actual history label of `q` at `u` is 1, and exactly (0, 0, 1) and (0, 1, 2) when it is 0: both rows occur and no
other row does. -/
theorem support_curve_rows_exact_of_not_four_arc_loop_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1)
    (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ)
    (hgap : v = u + ρ + 3) (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hno : ¬ ∃ c : Cell, ∀ z : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) :
    (historyParity Parity.blank blank_blockAligned u q = 1 →
        ∀ t : Nat × Nat × Nat, CurveRows u ρ q t ↔ (t = (0, 1, 0) ∨ t = (1, 2, 0))) ∧
      (historyParity Parity.blank blank_blockAligned u q = 0 →
        ∀ t : Nat × Nat × Nat, CurveRows u ρ q t ↔ (t = (0, 0, 1) ∨ t = (0, 1, 2))) := by
  obtain ⟨x, hx, hpx⟩ :=
    support_curve_has_even_cell_of_not_four_arc_loop_of_gap_three u v ρ hu hv huv h hρ hgap q hq hno
  obtain ⟨r₀₀, r₀₁, -, -⟩ := support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hx
  obtain ⟨m₀, m₁⟩ := support_curve_rows_of_gap_three u v ρ hu hv huv h hρ hgap q hq
  have hrow : ∀ t : Nat × Nat × Nat, visitTriple u ρ x = t → CurveRows u ρ q t := fun t ht =>
    (curveRows_iff u ρ q t).mpr ⟨x, (curveIncident_iff u q x).mp hx, (visitTriple_eq u ρ x).symm.trans ht⟩
  refine ⟨fun hb t => ⟨(m₁ hb).2 t, fun ht => ?_⟩, fun hb t => ⟨(m₀ hb).2 t, fun ht => ?_⟩⟩
  · rcases ht with rfl | rfl
    · exact hrow _ (r₀₁.mp ⟨hpx, hb⟩)
    · exact (m₁ hb).1
  · rcases ht with rfl | rfl
    · exact hrow _ (r₀₀.mp ⟨hpx, hb⟩)
    · exact (m₀ hb).1

#print axioms carryingLap_pred_of_gap_three
#print axioms all_odd_support_curve_is_four_arc_loop_of_gap_three
#print axioms all_odd_four_arc_block_symbols
#print axioms all_odd_four_arc_block_passes_of_gap_three
#print axioms all_odd_four_arc_block_tiles_of_gap_three
#print axioms four_arc_loop_components_of_gap_three
#print axioms support_curve_has_even_cell_of_not_four_arc_loop_of_gap_three
#print axioms support_curve_rows_exact_of_not_four_arc_loop_of_gap_three

end TurmiteLean.Highways.PlateauFourArcReduction
