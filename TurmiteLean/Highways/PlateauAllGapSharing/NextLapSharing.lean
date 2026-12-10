import TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion

/-!
# Public next-lap sharing: the south side of the top-right cell on the next origin curve suffices (new module)

New in the M2 milestone of 2026-12-09 on the all-gap visit criterion and the public next-lap sharing. It gives an
ordinary importable public name to the statement that the private `shares_of_onGamma_succ` of
`TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` (its lines 222 to 256 at commit 0a9680af) proves
there at every admissible gap: if the south side of the prescribed top-right cell lies on the origin curve of the lap
u + ρ + 1, a first-contact cell in a row ≥ 0 shares its base curve. In
`docs/m2_larger_gap_first_contact_shared_curve_audit.md` this is item (ii) of section 0 and the conditional route of
section 3 (its line 49), paper deductions there. It changes no existing module, definition or theorem statement:
`ShortestGap.lean` and its private helper stay as they are. It imports
`TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion` only, whose public `topRight_cell_shares_iff_visit` it
applies; every other declaration it uses is reached through that import.

**Setting.** As in `VisitCriterion`: t(i) for `returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`; F for
`walkFootprint Parity.blank (t u) (t v)`, the HALF-OPEN walk footprint, the head cells of the actual walk at the times
t u, …, t v − 1; r = u + ρ; σ_m for `lapIter m Parity.blank`, T_m for `tiling (lapIter m Parity.blank)`, its tiling,
and Γ_m for its origin curve (`OnGamma (lapIter m Parity.blank)`); δ for `labelDifference u v`, the sum of the actual
history labels read at the returns u and v; M for `returnMask u v`, which is `changeMask δ`. A cell `c` is top-right
in F by the conjunction of `ShortestGap.lean` lines 224 to 232 at commit 0a9680af, written out in the statement. Write
q★ for `⟨c, Side.south⟩` and, in this text only, Shares for the proposition

  `∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
    (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩`,

which the statement writes out (it has no definition of its own); `y` and `b` are existential. Visit is the
proposition so named in `VisitCriterion`.

**What is proved.** `topRight_cell_shares_of_onGamma_succ`: if `u % 2 = 1`, `v % 2 = 1`, `u < v`,
`BlankReturnDataEq u v` and `FirstSinglePass u v ρ`, then for every cell `c` that is top-right in F,
`OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩` implies Shares. The cell is PRESCRIBED: it is bound with
its top-right hypothesis before the statement, and q★ is the literal south side of that cell, in the premise and in
the conclusion.

**Hypotheses.** Exactly the base hypotheses of `topRight_cell_shares_iff_visit`, in the same order (the indices,
`u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ`, the cell and its top-right
conjunction), then the one premise on the lap u + ρ + 1. There is no gap equality and no gap inequality other than
`u < v`: the statement holds at every admissible gap. There is no lower bound and no parity hypothesis on ρ, no
hypothesis on the two-step slide in either direction (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation),
no terminal hypothesis and none that selects a sharing contact.

**How (the commission's short route).**
 (1) δ q★ = 1 by `topRight_cell_south_support_side` at the prescribed `c` (labels read at the returns u and v).
 (2) Confinement, the private `onCompanion_of_onGamma_next`: `lapIter_succ'` writes σ_{u+ρ+1} as
     `lapSymbols σ_{u+ρ}`, and `onGamma_lap_confined` at σ_{u+ρ} puts q★ on Γ_r or on a companion attached by the
     lap u + ρ (`OnCompanion`). Γ_r is excluded: δ vanishes on Γ_r by `labelDifference_zero_on_gamma` at the offset
     k = ρ, while δ q★ = 1 (`parity_one_ne_zero`).
 (3) The attachment: `OnCompanion σ_{u+ρ} q★` gives a cell `x` and a side `w` with `AttachedAt σ_{u+ρ} x w`, whose
     first conjunct is `visitCount (lapIter (u + ρ) Parity.blank) x = 1`, and a connection in T_r from ⟨x, w⟩ to q★.
 (4) The transfer, the private `connection_transfer`: the symmetry of curve connection
     (`Configuration.curve_equivalence`) turns the T_r connection from ⟨x, w⟩ to q★ into one from q★ to ⟨x, w⟩, and
     `connected_iff_of_agree` carries it to T_u, because the tiles of T_r and T_u agree at every cell of the T_u
     component of q★. That agreement is the private `component_tile_agree`, by induction over the laps u + k with
     k ≤ ρ: no cell of that component is visited by a lap u + k with k < ρ (the private `component_cell_unvisited`:
     such a cell has a side with δ = 1, by constancy along T_u curves, and a visit would give it a side on Γ_{u+k},
     where δ = 0 by `labelDifference_zero_on_gamma` at the offset k, so it would lie in M by `changeMask_of_sides_ne`,
     where `zero_below` gives the count 0); so none is exchanged (`not_exchanged_of_zero`) and its tile is kept
     (`tiling_lap_of_not`, with `lapIter_succ'`).
 (5) Visit holds with z = x and s = w (the count 1 is positive), so the reverse direction of
     `topRight_cell_shares_iff_visit` gives Shares.
Offsets are added to the variable indices only (u + ρ + 1 is the successor of the variable index u + ρ); no lap,
field, visit count, label, walk, footprint, tiling or curve is evaluated at a concrete index.

**Inherited, not reproved.** `topRight_cell_shares_iff_visit` (`PlateauAllGapSharing.VisitCriterion`, the sibling
module); `topRight_cell_south_support_side` (`PlateauSouthSupportSide.SouthSide`); `labelDifference_zero_on_gamma`
and `parity_one_ne_zero` (`PlateauFirstContact.Bounds`); `zero_below` (`PlateauFirstContact.StoppedShadow`);
`SinglePass` and `FirstSinglePass` (`PlateauFirstContact.Contact`); `labelDifference`, `returnMask` and
`labelDifference_admissible` (`PlateauSeparation.Shadow`); `AdmissibleChange` with its field `arc_constant`,
`AdmissibleChange.constant_on_connected` and `changeMask` (`Parity.AdmissibleChange`); `AttachedAt`, `OnCompanion`,
`GammaCell`, `gammaCell_iff` and `onGamma_lap_confined` (`Parity.Companions`); `OnGamma`, `visitCount`, `lapSymbols`,
`Exchanged`, `tiling_lap_of_not` and `not_exchanged_of_zero` (`Parity.Lap`); `connected_iff_of_agree`
(`Parity.ContactPersistence`); `Configuration.CurveConnected` and `Configuration.curve_equivalence`
(`TilingConnectivity`); `Parity.blank`, `blank_blockAligned`, `BlockAligned.finiteRotorSupport`, `returnTime` and
`lapIter_succ'` (`Parity.Returns`); `walkFootprint` (`Parity.NonRepetition`); `BlankReturnDataEq`
(`Parity.ReturnDataBridge`); `lapIter` (`Parity.Transport`); `tiling`, `entryPair`, `arcEntry`, `arcEntry_mem` and
`arcEntry_pair` (`Parity.Symbols`); `oddColour` and `Tile.mate` (`TruchetTiles`).

**Proved again, privately.** From `TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` (frozen; its
helpers are private and cannot be reached from another module, and those of `VisitCriterion` are private too):
`arcEntry_label_eq` (its line 130), `changeMask_of_sides_ne` (138), `onCompanion_of_onGamma_next` (162),
`component_cell_unvisited` (175), `component_tile_agree` (191) and `connection_transfer` (209), each with its
statement and proof unchanged. None of them takes a gap hypothesis. The steps of the private `shares_of_onGamma_succ`
after the transfer (its lines 243 to 256: δ = 1 at the attachment side, the mask, the single pass and the row) are
not repeated here: they are the reverse direction of `topRight_cell_shares_iff_visit`, applied in step (5).

**The theorem is CONDITIONAL** on its hypotheses, the premise on the lap u + ρ + 1 included. This module does not
assert that a pair of returns with these hypotheses exists, nor that none exists; it asserts for no pair that q★ lies
on Γ_{r+1}, nor Visit, nor Shares, and it does not decide on which later origin curve q★ lies. Every helper is private.

**Still open, and outside this module.** The existence of an actual pair with these hypotheses; whether q★ lies on
Γ_{r+1} at a given pair; whether Visit (and so Shares) holds at every strict-gap pair, an open problem; base anchors,
terminal pairs and reachability.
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

/-- Step (2), model `ShortestGap.lean:162`, unchanged: a δ = 1 half-edge of Γ_{u+ρ+1} lies on a companion. -/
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

/-- Step (4), model `ShortestGap.lean:175`, unchanged: no cell of the T_u curve of q is visited below u + ρ. -/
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

/-- Step (4), model `ShortestGap.lean:191`, unchanged: such a cell has one tile in T_{u+k} (k ≤ ρ) and in T_u. -/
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

/-- Step (4), model `ShortestGap.lean:209`, unchanged: a T_{u+ρ} connection to q is a T_u connection from q. -/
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

/-- **At every admissible gap, if the south side of the prescribed top-right cell lies on the origin curve of the lap
at u + ρ + 1, a first-contact cell in a row ≥ 0 shares its base curve.** For odd return indices `u < v` of the blank
start with equal return data and least single-pass offset ρ, let `c` be a top-right cell of the half-open walk
footprint of the times t u, …, t v − 1, where t i is `returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`.
If the south side of `c` lies on the origin curve of the stage field at u + ρ + 1, then some cell `y` of the return
mask passed exactly once by the lap at u + ρ, in a row ≥ 0, has a side `b` with label difference 1 whose half-edge is
curve-connected to the south side of `c` in the tiling of the stage field at `u`. No gap hypothesis is assumed. -/
theorem topRight_cell_shares_of_onGamma_succ (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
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
    (hg : OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩) :
    ∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩ := by
  -- (1) δ = 1 at the south side of the prescribed cell (labels read at the returns u and v)
  have hq : labelDifference u v ⟨c, Side.south⟩ = 1 :=
    PlateauSouthSupportSide.topRight_cell_south_support_side u v hu hv huv h c hc
  -- (2) and (3) confinement, Γ_{u+ρ} excluded: an attachment site x of the lap u + ρ, counted once, and a side w
  -- with a connection in T_{u+ρ} from ⟨x, w⟩ to the south side of c
  obtain ⟨x, w, ⟨hx₁, -, -⟩, hxq⟩ := onCompanion_of_onGamma_next u v ρ hu hv h hρ ⟨c, Side.south⟩ hq hg
  -- (4) the whole-component tile agreement: a connection in T_u from the south side of c to ⟨x, w⟩
  have hconn := connection_transfer u v ρ hu hv h hρ ⟨c, Side.south⟩ hq ⟨x, w⟩ hxq
  -- (5) x and w witness the visit; the reverse direction of the visit criterion gives the sharing
  exact (topRight_cell_shares_iff_visit u v ρ hu hv huv h hρ c hc).mpr
    ⟨x, w, hconn, Nat.lt_of_lt_of_eq Nat.zero_lt_one hx₁.symm⟩

#print axioms topRight_cell_shares_of_onGamma_succ

end TurmiteLean.Highways.PlateauAllGapSharing
