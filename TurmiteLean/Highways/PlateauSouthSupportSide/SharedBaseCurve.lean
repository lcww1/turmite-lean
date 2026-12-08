import TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide
import TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell

/-!
# A shared base curve at v = u + ρ + 2: a first-contact cell in a row ≥ 0 on the curve of ⟨c, south⟩ (new module)

New in the M2 milestone of 2026-12-06. It formalises the shared-curve corollary of section 5 of
`docs/m2_lower_row_separation_equality_case_report.md` (its steps 1 to 12, a paper deduction there from the premise
P★), with P★ supplied by `topRight_cell_south_support_side` of the sibling module
`TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide`, which is applied inside the proof. It changes no existing
module, definition or theorem statement. It imports that sibling module and
`TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell`; every other declaration it uses is reached through
these imports.

**Setting.** For return indices `u` and `v` of the blank start write t(r) for
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport r`; F for `walkFootprint Parity.blank (t u) (t v)`,
the HALF-OPEN walk footprint, the head cells of the actual walk at the times t u, …, t v − 1; T_k for
`tiling (lapIter k Parity.blank)`, the tiling of the stage field at `k`, and Γ_k for its origin curve (`OnGamma`); δ
for `labelDifference u v`, the sum of the actual history labels at the returns `u` and `v`; and M for
`returnMask u v`. A cell `c` is top-right in F when `c ∈ F`, `d.2 ≤ c.2` for every `d ∈ F` and `d.1 ≤ c.1` for every
`d ∈ F` with `d.2 = c.2`. A first-contact cell is a cell `y` with `SinglePass u v ρ y`: `y ∈ M` and `y` is passed
exactly once by the lap of `lapIter (u + ρ) Parity.blank`. Write r = u + ρ, q★ = ⟨c, Side.south⟩, and C★ for the
T_u component of q★.

**What is proved.** `topRight_cell_shared_base_curve`: if `u % 2 = 1`, `v % 2 = 1`, `u < v`,
`BlankReturnDataEq u v`, `FirstSinglePass u v ρ` and `v = u + ρ + 2`, then for every cell `c` that is top-right in F
there are a cell `y` and a side `b` with `SinglePass u v ρ y`, `0 ≤ y.2`, `labelDifference u v ⟨y, b⟩ = 1` and
`(tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩`. The cell `c` is PRESCRIBED, the same cell
to which `topRight_cell_south_support_side` applies, bound with its top-right hypothesis before the existential; `y`
and `b` are existential.

**Hypotheses.** Exactly `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ`,
`v = u + ρ + 2` and the top-right conjunction for `c`. There is no lower bound on ρ, no parity hypothesis on ρ, no
hypothesis on the two-step slide in either direction (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation),
and no hypothesis on a side of `c`, on a cell `y` or on a lap after u + ρ. `u < v` is kept although the gap equality
implies it.

**How (the commission's route, in its order).**
(b1) `topRight_cell_south_support_side` gives δ q★ = 1. `onGamma_next_lap`: some lap u + m with m < v − u has q★ on
its origin curve (otherwise `historyParity_blank_const_off_gamma` and `parity_double` would give δ q★ = 0), none with
m ≤ ρ has (`labelDifference_zero_on_gamma`), and the gap equality leaves m = ρ + 1: q★ lies on Γ_{r+1}.
(b2) `onCompanion_of_onGamma_next`: `lapIter_succ'` and `onGamma_lap_confined` place q★ on Γ_r or on a companion
attached by the lap r; Γ_r is excluded, δ being 0 there (`labelDifference_zero_on_gamma` at the offset ρ). By
`OnCompanion` and `AttachedAt` there are a cell `y`, passed once and exchanged by the lap r, and a side `b` with
⟨y, b⟩ off Γ_r and connected to q★ in T_r.
(b3) THE COMPONENT AGREEMENT. `changeMask_of_sides_ne`, the mask helper: two sides of a cell with different values
of an admissible δ lie on the two different arcs of its tile, so the two entry sides carry those values and the cell
is in the toggle mask (`arcEntry_pair`, with the arc constancy of `arcEntry_label_eq`). `component_cell_unvisited`: a
cell `z` with a side ⟨z, s₁⟩ on C★ has δ ⟨z, s₁⟩ = 1 (`AdmissibleChange.constant_on_connected` in T_u); a visit by a
lap u + k with k < ρ would give `z` a side on Γ_{u+k} (`gammaCell_iff`) with δ = 0 (`labelDifference_zero_on_gamma`),
so `z ∈ M` (`changeMask_of_sides_ne`), against `zero_below`. `component_tile_agree`: with zero visits the tile of `z`
is kept from lap to lap (`not_exchanged_of_zero`, `tiling_lap_of_not`, `lapIter_succ'`), by induction on k ≤ ρ; so
T_r and T_u agree on every cell incident to C★. The exchanges of the lap r take effect only in T_{r+1} and are not
needed. `connection_transfer`: `connected_iff_of_agree` with T = T_u and T′ = T_r transfers the attachment connection
back to T_u, giving `(tiling (lapIter u Parity.blank)).CurveConnected q★ ⟨y, b⟩`.
(b4) δ ⟨y, b⟩ = 1 by constancy on C★. The visit of `y` by the lap r gives a side ⟨y, s₀⟩ on Γ_r (`gammaCell_iff`),
where δ = 0 (`labelDifference_zero_on_gamma` at the offset ρ); so `y ∈ M` (`changeMask_of_sides_ne`), and with the
visit count 1 of the attachment this is `SinglePass u v ρ y`.
(b5) `topRight_cell_not_connected_lower_support` at s = `Side.south` rules out y.2 ≤ −1, so 0 ≤ y.2.

**Remarks (no hypothesis, no new theorem; nothing below is used in the proof).** By `gap_bound_parity`
(u + ρ + 2 + ρ % 2 ≤ v) the gap equality forces ρ to be even. At ρ = 4 it reads v = u + 6, and `slide_requires_five`
(`BlankReturnDataEq (u + 2) (v + 2) → 5 ≤ ρ`, under the same return hypotheses) already forces the failure of the
immediate two-step slide in that special case. The witness `y` is existential at each pair satisfying the
hypotheses.

**Inherited, not reproved.** `topRight_cell_south_support_side` (`PlateauSouthSupportSide.SouthSide`);
`topRight_cell_not_connected_lower_support` (`PlateauLowerRowSeparation.TopRightCell`);
`historyParity_blank_const_off_gamma`, `labelDifference_zero_on_gamma` and `parity_one_ne_zero` (`Bounds`);
`zero_below` (`StoppedShadow`); `SinglePass` and `FirstSinglePass` (`Contact`); `labelDifference`, `returnMask` and
`labelDifference_admissible` (plateau-separation shadow module); `AdmissibleChange` with its field `arc_constant`,
`AdmissibleChange.constant_on_connected` and `changeMask` (`AdmissibleChange`); `historyParity` (`DecisionDomains`);
`OnGamma`, `visitCount`, `lapSymbols`, `Exchanged`, `tiling_lap_of_not` and `not_exchanged_of_zero` (`Lap`);
`AttachedAt`, `OnCompanion`, `GammaCell`, `gammaCell_iff` and `onGamma_lap_confined` (`Companions`);
`connected_iff_of_agree` (`ContactPersistence`); `CurveConnected` and `curve_equivalence` (`TilingConnectivity`);
`blank`, `blank_blockAligned`, `BlockAligned.finiteRotorSupport`, `returnTime` and `lapIter_succ'` (`Returns`);
`walkFootprint` (`NonRepetition`); `BlankReturnDataEq` (`ReturnDataBridge`); `parity_double` (`Propagation`);
`tiling`, `entryPair`, `arcEntry`, `arcEntry_mem` and `arcEntry_pair` (`Symbols`); `lapIter` (`Transport`);
`oddColour` and `Tile.mate` (`TruchetTiles`).

**The theorem is CONDITIONAL** on its hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists. Every helper is private.

**Still open, and outside this module.** The existence of an actual pair with these hypotheses, sharing for a
prescribed upper contact, and the general same-side case v > u + ρ + 2 remain open; nothing here concerns base
anchors, terminal pairs or reachability. Offsets are added to the variable indices only; no stage is evaluated at a
concrete index.
-/

namespace TurmiteLean.Highways.PlateauSouthSupportSide
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- An admissible δ takes the same value at a side and at the entry side of that side's arc (`arc_constant`). -/
private theorem arcEntry_label_eq {σ : SymbolField} {V : Cell → Bool} {δ : Labels} (hδ : AdmissibleChange σ V δ)
    (x : Cell) (s : Side) : δ ⟨x, arcEntry (oddColour x) (tiling σ x) s⟩ = δ ⟨x, s⟩ := by
  rcases arcEntry_mem (oddColour x) (tiling σ x) s with e | e
  · rw [e]
  · rw [e]
    exact hδ.arc_constant ⟨x, s⟩

/-- THE MASK HELPER, steps (b3) and (b4): two sides of a cell with different admissible δ put it in the mask. -/
private theorem changeMask_of_sides_ne {σ : SymbolField} {V : Cell → Bool} {δ : Labels}
    (hδ : AdmissibleChange σ V δ) (x : Cell) (s₁ s : Side) (hne : δ ⟨x, s₁⟩ ≠ δ ⟨x, s⟩) : changeMask δ x := by
  have hu : s ≠ s₁ := by
    intro e
    rw [e] at hne
    exact hne rfl
  have hm : s ≠ (tiling σ x).mate s₁ := by
    intro e
    rw [e] at hne
    exact hne (hδ.arc_constant ⟨x, s₁⟩).symm
  have a₁ := arcEntry_label_eq hδ x s₁
  have a₂ := arcEntry_label_eq hδ x s
  show δ ⟨x, (entryPair (oddColour x)).1⟩ ≠ δ ⟨x, (entryPair (oddColour x)).2⟩
  rcases arcEntry_pair (oddColour x) (tiling σ x) s₁ s hu hm with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₁] at a₁
    rw [e₂] at a₂
    rw [a₁, a₂]
    exact hne
  · rw [e₁] at a₁
    rw [e₂] at a₂
    rw [a₁, a₂]
    exact fun e => hne e.symm

/-- Step (b1): at v = u + ρ + 2 a half-edge with δ = 1 lies on the origin curve of the lap u + ρ + 1. -/
private theorem onGamma_next_lap (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 2) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) : OnGamma (lapIter (u + ρ + 1) Parity.blank) q := by
  have hlap : ∃ m, m < v - u ∧ OnGamma (lapIter (u + m) Parity.blank) q := by
    apply Classical.byContradiction
    intro hno
    have hoff : ∀ m, m < v - u → ¬ OnGamma (lapIter (u + m) Parity.blank) q :=
      fun m hm hg => hno ⟨m, hm, hg⟩
    have hc := historyParity_blank_const_off_gamma u (v - u) q hoff
    rw [Nat.add_sub_of_le (Nat.le_of_lt huv)] at hc
    have hz : labelDifference u v q = 0 := by
      show historyParity Parity.blank blank_blockAligned u q + historyParity Parity.blank blank_blockAligned v q = 0
      rw [hc]
      exact parity_double _
    rw [hq] at hz
    exact parity_one_ne_zero hz
  obtain ⟨m, hm, hg⟩ := hlap
  rcases Nat.lt_or_ge ρ m with hlt | hge
  · have e : u + m = u + ρ + 1 := by omega
    rw [e] at hg
    exact hg
  · exfalso
    have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ m hge q hg
    rw [hq] at hz
    exact parity_one_ne_zero hz

/-- Step (b2): such a half-edge on the origin curve of the lap u + ρ + 1 lies on a companion of the lap u + ρ. -/
private theorem onCompanion_of_onGamma_next (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (hg : OnGamma (lapIter (u + ρ + 1) Parity.blank) q) :
    OnCompanion (lapIter (u + ρ) Parity.blank) q := by
  rw [lapIter_succ'] at hg
  rcases onGamma_lap_confined (lapIter (u + ρ) Parity.blank) q hg with hg₀ | hcomp
  · exfalso
    have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl ρ) q hg₀
    rw [hq] at hz
    exact parity_one_ne_zero hz
  · exact hcomp

/-- Step (b3): no cell of the T_u component of a half-edge with δ = 1 is visited by a lap u + k with k < ρ. -/
private theorem component_cell_unvisited (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (z : Cell) (s₁ : Side)
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected q ⟨z, s₁⟩) :
    ∀ k, k < ρ → visitCount (lapIter (u + k) Parity.blank) z = 0 := by
  intro k hk
  have hδ := labelDifference_admissible u v hu hv h
  have h₁ : labelDifference u v ⟨z, s₁⟩ = 1 := (hδ.constant_on_connected hz).symm.trans hq
  apply Classical.byContradiction
  intro hne
  obtain ⟨s, hs⟩ := (gammaCell_iff (lapIter (u + k) Parity.blank) z).mpr (Nat.pos_of_ne_zero hne)
  have h₀ := labelDifference_zero_on_gamma u v ρ hu hv h hρ k (Nat.le_of_lt hk) ⟨z, s⟩ hs
  have hm : returnMask u v z := changeMask_of_sides_ne hδ z s₁ s (by rw [h₁, h₀]; exact parity_one_ne_zero)
  exact hne (zero_below u v ρ hu hv h hρ k hk z hm)

/-- Step (b3): the tile of such a cell is the same in T_{u+k} as in T_u for every k ≤ ρ (so T_r = T_u there). -/
private theorem component_tile_agree (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (z : Cell) (s₁ : Side)
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected q ⟨z, s₁⟩) :
    ∀ k, k ≤ ρ → tiling (lapIter (u + k) Parity.blank) z = tiling (lapIter u Parity.blank) z := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.add_zero]
  | succ k ih =>
    intro hk
    have h₀ := component_cell_unvisited u v ρ hu hv h hρ q hq z s₁ hz k (by omega)
    have e : u + (k + 1) = u + k + 1 := (Nat.add_assoc u k 1).symm
    rw [e, lapIter_succ', tiling_lap_of_not _ z (not_exchanged_of_zero _ z h₀)]
    exact ih (by omega)

/-- Step (b3): a T_r connection from a half-edge to q, for q with δ q = 1, is a T_u connection from q. -/
private theorem connection_transfer (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (p : LatticeHalfEdge)
    (hp : (tiling (lapIter (u + ρ) Parity.blank)).CurveConnected p q) :
    (tiling (lapIter u Parity.blank)).CurveConnected q p := by
  have hagree : ∀ p' : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q p' →
      tiling (lapIter (u + ρ) Parity.blank) p'.cell = tiling (lapIter u Parity.blank) p'.cell := by
    intro p' hp'
    exact component_tile_agree u v ρ hu hv h hρ q hq p'.cell p'.side hp' ρ (Nat.le_refl ρ)
  exact (connected_iff_of_agree (tiling (lapIter u Parity.blank)) (tiling (lapIter (u + ρ) Parity.blank)) q
    hagree p).mp ((Configuration.curve_equivalence _).symm hp)

/-- **At v = u + ρ + 2 a first-contact cell in a row ≥ 0 has a support side on the curve of the south side of the
prescribed top-right cell.** For odd return indices `u < v` of the blank start with equal return data, least
single-pass offset `ρ` and `v = u + ρ + 2`, let `c` be a top-right cell of the half-open walk footprint of the times
t u, …, t v − 1, where t r is `returnTime Parity.blank blank_blockAligned.finiteRotorSupport r`. Then some cell `y`
of the return mask passed exactly once by the lap at `u + ρ`, in a row ≥ 0, has a side `b` with label difference 1
whose half-edge is curve-connected to the south side of `c` in the tiling of the stage field at `u`. No lower bound on
`ρ` and no hypothesis on the two-step slide is assumed; the label 1 at the south side of `c` is the theorem of the
sibling module, applied to the same `c`. -/
theorem topRight_cell_shared_base_curve (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 2) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    ∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩ := by
  -- (b1) contract A at the prescribed cell, and the lap r + 1 = u + ρ + 1 of its south side
  have hq : labelDifference u v ⟨c, Side.south⟩ = 1 := topRight_cell_south_support_side u v hu hv huv h c hc
  have hg := onGamma_next_lap u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hq
  -- (b2) an attachment site y of the lap r and a side b connected to the south side of c in T_r
  obtain ⟨y, b, ⟨hy₁, -, -⟩, hyq⟩ := onCompanion_of_onGamma_next u v ρ hu hv h hρ ⟨c, Side.south⟩ hq hg
  -- (b3) the component agreement, and the transfer of the attachment connection to T_u
  have hconn := connection_transfer u v ρ hu hv h hρ ⟨c, Side.south⟩ hq ⟨y, b⟩ hyq
  -- (b4) δ = 1 at ⟨y, b⟩ and δ = 0 at a side of y on the origin curve of the lap r: y is in the mask
  have hδ := labelDifference_admissible u v hu hv h
  have hb : labelDifference u v ⟨y, b⟩ = 1 := (hδ.constant_on_connected hconn).symm.trans hq
  obtain ⟨s₀, hs₀⟩ := (gammaCell_iff (lapIter (u + ρ) Parity.blank) y).mpr
    (Nat.lt_of_lt_of_eq Nat.zero_lt_one hy₁.symm)
  have h₀ := labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl ρ) ⟨y, s₀⟩ hs₀
  have hmask : returnMask u v y := changeMask_of_sides_ne hδ y b s₀ (by rw [hb, h₀]; exact parity_one_ne_zero)
  -- (b5) the lower-row separation at s = Side.south puts y in a row ≥ 0
  have hrow : 0 ≤ y.2 := by
    apply Classical.byContradiction
    intro hneg
    exact PlateauLowerRowSeparation.topRight_cell_not_connected_lower_support u v hu hv huv h c hc y
      (by omega) b hb Side.south hconn
  exact ⟨y, b, ⟨hmask, hy₁⟩, hrow, hb, hconn⟩

#print axioms topRight_cell_shared_base_curve

end TurmiteLean.Highways.PlateauSouthSupportSide
