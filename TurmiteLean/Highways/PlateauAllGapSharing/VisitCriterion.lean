import TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide
import TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell

/-!
# The all-gap visit criterion: sharing the base curve of the south side of the top-right cell (new module)

New in the M2 milestone of 2026-12-09 on the all-gap visit criterion and the public next-lap sharing. It formalises
the criterion of section 4 of `docs/m2_larger_gap_first_contact_shared_curve_audit.md` (its lines 53 to 65, a paper
deduction there: the target (T) holds at a pair exactly when (V) some cell of the base curve of q★ has a positive
visit count in the lap u + ρ), at every admissible gap. It changes no existing module, definition or theorem
statement. It imports `TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide` and
`TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell`; every other declaration it uses is reached through
these imports.

**Setting.** For return indices `u` and `v` of the blank start write t(i) for
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`; F for `walkFootprint Parity.blank (t u) (t v)`, the
HALF-OPEN walk footprint, the head cells of the actual walk at the times t u, …, t v − 1; r = u + ρ; σ_m for
`lapIter m Parity.blank`, T_m for `tiling (lapIter m Parity.blank)`, its tiling, and Γ_m for its origin curve
(`OnGamma (lapIter m Parity.blank)`); h_m for the actual history label `historyParity Parity.blank
blank_blockAligned m`, the parity of the actual crossing counter at the time t(m); δ for `labelDifference u v`, which
is h_u + h_v (labels read at the returns u and v); and M for `returnMask u v`, which is `changeMask δ`. A cell `c` is
top-right in F when `c ∈ F`, `d.2 ≤ c.2` for every `d ∈ F` and `d.1 ≤ c.1` for every `d ∈ F` with `d.2 = c.2`: the
conjunction of `ShortestGap.lean` lines 224 to 232 at commit 0a9680af, written out in the statement. Write q★ for
`⟨c, Side.south⟩` and, in this text only, Shares and Visit for the propositions

  Shares: `∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
    (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩`,
  Visit: `∃ z : Cell, ∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨z, s⟩ ∧
    0 < visitCount (lapIter (u + ρ) Parity.blank) z`,

which the statement writes out (neither has a definition of its own); `y`, `b`, `z` and `s` are existential.
`SinglePass u v ρ y` is `returnMask u v y ∧ visitCount (lapIter (u + ρ) Parity.blank) y = 1`. In Visit the visit is
to the CELL `z` (its visit count in the stage field at u + ρ), and the side `s` only witnesses the incidence of `z`
with the curve of q★ in T_u: there is no row, mask, label, exchange or origin-curve condition on ⟨z, s⟩.

**What is proved.** `topRight_cell_shares_iff_visit`: if `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`
and `FirstSinglePass u v ρ`, then for every cell `c` that is top-right in F, Shares ↔ Visit. The cell is PRESCRIBED:
it is bound with its top-right hypothesis before the statement, and q★ is the literal south side of that cell in both
existential statements.

**Hypotheses.** Exactly the ones listed, in that order, then the cell and its top-right conjunction. There is no gap
equality and no gap inequality other than `u < v`: the statement holds at every admissible gap (v = u + ρ + 2,
v = u + ρ + 3 and every larger gap alike). There is no lower bound and no parity hypothesis on ρ, no hypothesis on the
two-step slide in either direction (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation), no terminal
hypothesis, and none that selects a sharing contact or places q★ on a later origin curve.

**How (the commission's route, in its order).**
(⇒) Given Shares through `y` and `b`: the second conjunct of `SinglePass u v ρ y` is
`visitCount (lapIter (u + ρ) Parity.blank) y = 1`, so the count is positive; z = y and s = b, with the same T_u
connection.
(⇐) Given Visit through `z` and `s`, the private `witness_of_visit` keeps these `z` and `s` as the sharing witnesses:
 (a) δ q★ = 1 by `topRight_cell_south_support_side` at the prescribed `c` (labels read at the returns u and v);
 (b) δ⟨z, s⟩ = 1: δ is an admissible change of σ_u (`labelDifference_admissible`), so it is constant along the curves
     of T_u (`AdmissibleChange.constant_on_connected`), and the connection from q★ to ⟨z, s⟩ holds in T_u;
 (c) a side s₀ of `z` with ⟨z, s₀⟩ on Γ_r, from the positive count (`gammaCell_iff` at σ_{u+ρ});
 (d) δ⟨z, s₀⟩ = 0 by `labelDifference_zero_on_gamma` at the offset k = ρ (δ, read at the returns u and v, vanishes on
     the origin curve of σ_{u+ρ});
 (e) z ∈ M by the private `changeMask_of_sides_ne` for the admissible δ of σ_u: s₀ is neither s nor the mate of s in
     the tile of `z` in T_u (arc constancy, `arc_constant`), so `arcEntry_pair`, with the private
     `arcEntry_label_eq`, puts the two values 1 and 0 on the two entry sides of `z` (`changeMask`; `returnMask u v`
     is `changeMask δ`);
 (f) `SinglePass u v ρ z` by `mask_positive_iff_singlePass` at x = z, from z ∈ M and the positive count in the lap
     u + ρ;
 (g) 0 ≤ z.2: otherwise z.2 ≤ −1, and `topRight_cell_not_connected_lower_support` at y = z, b = s (where δ = 1 by
     (b)) and the side `Side.south` of `c` excludes the very T_u connection from q★ to ⟨z, s⟩.
The reverse direction of the theorem is then one anonymous-constructor step. Offsets are added to the variable
indices only; no lap, field, visit count, label, walk, footprint, tiling or curve is evaluated at a concrete index.

**Inherited, not reproved.** `topRight_cell_south_support_side` (`PlateauSouthSupportSide.SouthSide`);
`topRight_cell_not_connected_lower_support` (`PlateauLowerRowSeparation.TopRightCell`);
`labelDifference_zero_on_gamma` and `parity_one_ne_zero` (`PlateauFirstContact.Bounds`);
`mask_positive_iff_singlePass` (`PlateauFirstContact.StoppedShadow`); `SinglePass` and `FirstSinglePass`
(`PlateauFirstContact.Contact`); `labelDifference`, `returnMask` and `labelDifference_admissible`
(`PlateauSeparation.Shadow`); `AdmissibleChange` with its field `arc_constant`,
`AdmissibleChange.constant_on_connected` and `changeMask` (`Parity.AdmissibleChange`); `GammaCell` and
`gammaCell_iff` (`Parity.Companions`); `OnGamma` and `visitCount` (`Parity.Lap`); `Configuration.CurveConnected`
(`TilingConnectivity`); `Parity.blank`, `blank_blockAligned`, `BlockAligned.finiteRotorSupport` and `returnTime`
(`Parity.Returns`); `walkFootprint` (`Parity.NonRepetition`); `BlankReturnDataEq` (`Parity.ReturnDataBridge`);
`lapIter` (`Parity.Transport`); `historyParity` (`Parity.DecisionDomains`); `tiling`, `entryPair`, `arcEntry`,
`arcEntry_mem` and `arcEntry_pair` (`Parity.Symbols`); `oddColour` and `Tile.mate` (`TruchetTiles`).

**Proved again, privately.** From `TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` (frozen; its
helpers are private and cannot be reached from another module): `arcEntry_label_eq` (its line 130) and
`changeMask_of_sides_ne` (its line 138), each with its statement and proof unchanged. `witness_of_visit` is new: it
holds the steps (a) to (g) at the supplied `z` and `s`. Its steps (a) to (e) and (g) follow lines 237 to 238 and
244 to 255 of the private `shares_of_onGamma_succ` of that module, with the supplied `z`, `s` and positive count in
place of the attachment site, its side and its count 1; step (f) applies `mask_positive_iff_singlePass` where that
proof had the count 1 of the site.

**The theorem is CONDITIONAL** on its hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists; it asserts neither Visit nor Shares for any pair, and it does not decide on
which later origin curve q★ lies. Every helper is private.

**Still open, and outside this module.** The existence of an actual pair with these hypotheses; whether Visit (and so
Shares) holds at every strict-gap pair, an open problem; which later origin curve carries q★; base anchors, terminal
pairs and reachability.
-/

namespace TurmiteLean.Highways.PlateauAllGapSharing
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Model `ShortestGap.lean:130`, unchanged: an admissible δ takes one value on each tile arc (`arc_constant`). -/
private theorem arcEntry_label_eq {σ : SymbolField} {V : Cell → Bool} {δ : Labels} (hδ : AdmissibleChange σ V δ)
    (x : Cell) (s : Side) : δ ⟨x, arcEntry (oddColour x) (tiling σ x) s⟩ = δ ⟨x, s⟩ := by
  rcases arcEntry_mem (oddColour x) (tiling σ x) s with e | e
  · rw [e]
  · rw [e]
    exact hδ.arc_constant ⟨x, s⟩

/-- Model `ShortestGap.lean:138`, unchanged: two sides of a cell with different admissible δ put it in the mask. -/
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

/-- Steps (a) to (g): a cell of the T_u curve of q★ with a positive count in the lap u + ρ is a sharing contact. -/
private theorem witness_of_visit (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1))
    (z : Cell) (s : Side) (hconn : (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨z, s⟩)
    (hpos : 0 < visitCount (lapIter (u + ρ) Parity.blank) z) :
    SinglePass u v ρ z ∧ 0 ≤ z.2 ∧ labelDifference u v ⟨z, s⟩ = 1 := by
  -- (a) δ = 1 at the south side of the prescribed cell (labels read at the returns u and v)
  have hq : labelDifference u v ⟨c, Side.south⟩ = 1 :=
    PlateauSouthSupportSide.topRight_cell_south_support_side u v hu hv huv h c hc
  -- (b) its transport along the base connection, which holds in T_u
  have hδ := labelDifference_admissible u v hu hv h
  have hs : labelDifference u v ⟨z, s⟩ = 1 := (hδ.constant_on_connected hconn).symm.trans hq
  -- (c) a side of z on the origin curve of the lap u + ρ, from the positive count
  obtain ⟨s₀, hs₀⟩ := (gammaCell_iff (lapIter (u + ρ) Parity.blank) z).mpr hpos
  -- (d) δ = 0 there, at the offset ρ
  have h₀ := labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl ρ) ⟨z, s₀⟩ hs₀
  -- (e) the two values put z in the return mask
  have hmask : returnMask u v z := changeMask_of_sides_ne hδ z s s₀ (by rw [hs, h₀]; exact parity_one_ne_zero)
  -- (f) mask and positive count in the lap u + ρ: a first-contact cell
  have hsp : SinglePass u v ρ z := (mask_positive_iff_singlePass u v ρ hu hv h hρ z).mp ⟨hmask, hpos⟩
  -- (g) the lower-row separation at the side Side.south of c, on the same T_u connection: a row ≥ 0
  have hrow : 0 ≤ z.2 := by
    apply Classical.byContradiction
    intro hneg
    exact PlateauLowerRowSeparation.topRight_cell_not_connected_lower_support u v hu hv huv h c hc z
      (by omega) s hs Side.south hconn
  exact ⟨hsp, hrow, hs⟩

/-- **At every admissible gap, a first-contact cell in a row ≥ 0 shares the base curve of the south side of the
prescribed top-right cell exactly when the lap at u + ρ visits a cell of that curve.** For odd return indices `u < v`
of the blank start with equal return data and least single-pass offset ρ, let `c` be a top-right cell of the
half-open walk footprint of the times t u, …, t v − 1, where t i is
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`. Then some cell `y` of the return mask passed
exactly once by the lap at u + ρ, in a row ≥ 0, has a side `b` with label difference 1 whose half-edge is
curve-connected to the south side of `c` in the tiling of the stage field at `u`, if and only if some cell `z` with a
side `s` whose half-edge is curve-connected to the south side of `c` in that tiling has a positive visit count in the
stage field at u + ρ. No gap hypothesis is assumed. -/
theorem topRight_cell_shares_iff_visit (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    ((∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
        (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩) ↔
      (∃ z : Cell, ∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨z, s⟩ ∧
        0 < visitCount (lapIter (u + ρ) Parity.blank) z)) := by
  constructor
  · -- (⇒) z = y and s = b: the single pass gives the positive count
    rintro ⟨y, b, hy, -, -, hconn⟩
    exact ⟨y, b, hconn, Nat.lt_of_lt_of_eq Nat.zero_lt_one hy.2.symm⟩
  · -- (⇐) the supplied z and s are the sharing witnesses
    rintro ⟨z, s, hconn, hpos⟩
    obtain ⟨hsp, hrow, hs⟩ := witness_of_visit u v ρ hu hv huv h hρ c hc z s hconn hpos
    exact ⟨z, s, hsp, hrow, hs, hconn⟩

#print axioms topRight_cell_shares_iff_visit

end TurmiteLean.Highways.PlateauAllGapSharing
