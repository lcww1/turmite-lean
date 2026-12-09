import TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount
import TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve

/-!
# Sharing at the shortest strict gap v = u + ρ + 3 and the lap of the south side of the top-right cell (new module)

New in the M2 milestone of 2026-12-09. It formalises the v = u + ρ + 3 equivalence of section 6 of
`docs/m2_larger_gap_first_contact_shared_curve_audit.md` (a paper deduction there, its line 90) and proves the
complementary statement and the exclusive alternatives. The audit has these two in another form: through the first
lap j whose origin curve contains the south side of the top-right cell, with failure of sharing exactly when
j = u + ρ + 2 (its line 90), and through the item (L4) of its section 5 (its line 76, a paper deduction resting on
private helpers), by which j is the only lap of [u, v) whose origin curve contains that south side. It changes no
existing module, definition or theorem statement. It imports the
sibling module `TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount`, whose
`firstContact_exchanged_of_gap_three` it applies, and `TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve`;
every other declaration it uses is reached through these imports.

**Setting.** For return indices `u` and `v` of the blank start write t(i) for
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`; F for `walkFootprint Parity.blank (t u) (t v)`, the
HALF-OPEN walk footprint, the head cells of the actual walk at the times t u, …, t v − 1; r = u + ρ; σ_m for
`lapIter m Parity.blank`, T_m for `tiling (lapIter m Parity.blank)`, its tiling, and Γ_m for its origin curve
(`OnGamma (lapIter m Parity.blank)`); h_m for the actual history label `historyParity Parity.blank
blank_blockAligned m`, the parity of the actual crossing counter at the time t(m); δ for `labelDifference u v`, which
is h_u + h_v; and M for `returnMask u v`. A cell `c` is top-right in F when `c ∈ F`, `d.2 ≤ c.2` for every `d ∈ F` and
`d.1 ≤ c.1` for every `d ∈ F` with `d.2 = c.2`: the conjunction of the public theorems at commit 45687bc3, written
out in each statement. Write q★ for `⟨c, Side.south⟩` and, in this text only, Shares for the proposition

  `∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
    (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩`,

which the statements write out (it has no definition of its own); `y` and `b` are existential.

**What is proved.** If `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ` and
`v = u + ρ + 3`, then for every cell `c` that is top-right in F (the cell is PRESCRIBED: it is bound with its top-right
hypothesis before the statement, and q★ is the literal south side of that cell):
* `topRight_cell_shares_iff_onGamma_succ`: Shares ↔ `OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩`;
* `topRight_cell_not_shares_iff_onGamma_succ_succ`: ¬ Shares ↔
  `OnGamma (lapIter (u + ρ + 2) Parity.blank) ⟨c, Side.south⟩`;
* `topRight_cell_onGamma_succ_xor_succ_succ`: q★ lies on Γ_{r+1} and not on Γ_{r+2}, or on Γ_{r+2} and not on
  Γ_{r+1}.

**Hypotheses.** Exactly the ones listed, in that order, then the cell and its top-right conjunction. There is no
lower bound and no parity hypothesis on ρ (with `u` and `v` odd, v − u = ρ + 3 is even, so the gap equality forces ρ
to be odd: a remark, not a hypothesis, and not used below), no hypothesis on the two-step slide in either direction
(neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation), and none on the history label at q★, on an exchange on
its curve or on a preselected sharing contact. `u < v` is kept although the gap equality implies it.

**How (the commission's route, in its order).**
(e0) `onGamma_succ_or_succ_succ`: δ q★ = 1 by `topRight_cell_south_support_side` at the prescribed `c`. As in the
private `onGamma_next_lap` of `PlateauSouthSupportSide.SharedBaseCurve`, but at the gap 3: some lap u + m with
m < v − u has q★ on its origin curve (otherwise `historyParity_blank_const_off_gamma` would make h_v q★ = h_u q★ and
δ q★ = 0 by `parity_double`), none with m ≤ ρ has (`labelDifference_zero_on_gamma`), and only r + 1 and r + 2 lie
strictly between r and v: q★ lies on Γ_{r+1} or on Γ_{r+2}.
(e1) `shares_of_onGamma_succ`, with NO gap equality: from q★ on Γ_{r+1}, the steps of
`topRight_cell_shared_base_curve` after its use of the gap (its lines 237 to 253). `onCompanion_of_onGamma_next`
(`lapIter_succ'`, `onGamma_lap_confined`, Γ_r excluded by `labelDifference_zero_on_gamma`) gives a cell `y` passed
once and exchanged by the lap r (`AttachedAt`) and a side `b` with ⟨y, b⟩ connected to q★ in T_r. The whole-component
tile agreement: `component_cell_unvisited` (no cell of the T_u curve of q★ is visited by a lap u + k with k < ρ:
`changeMask_of_sides_ne` and `zero_below`) and `component_tile_agree` (T_{u+k} and T_u agree on those cells for
k ≤ ρ: `not_exchanged_of_zero`, `tiling_lap_of_not`); `connection_transfer` (`connected_iff_of_agree`) carries the
T_r connection to T_u. Then δ⟨y, b⟩ = 1 by constancy along T_u curves, y ∈ M by `changeMask_of_sides_ne` with a side
of y on Γ_r where δ = 0, `SinglePass u v ρ y` from the visit count 1, and 0 ≤ y.2 by
`topRight_cell_not_connected_lower_support` at s = `Side.south`.
(e2) `onGamma_succ_of_shares`: given Shares. (1) `firstContact_exchanged_of_gap_three` (the count module) at the
sharing contact `y`: the lap r exchanges y. (2) ⟨y, b⟩ lies on no Γ_{u+m} with m ≤ ρ, δ being 0 there
(`labelDifference_zero_on_gamma`). (3) The label at the return index r: the stage certificate at r (a certificate of
σ_r for the tiling T_r, origin label `originIter (u + ρ) 0`, labels h_r by `stageCertificate_eq_history`) gives the
side b the origin label plus one, by the flip law: y is passed once by Γ_r, which traverses the other arc of y, and
the lap r exchanges y (`flip_label_off_gamma`, from `Certificate.flip_law_fst` and `Certificate.flip_law_snd`). With
`originIter_eq` and `natParity_succ`, h_r⟨y, b⟩ = natParity (u + ρ + 1). (4) The label at the
return index u: ⟨y, b⟩ is off Γ_{u+m} for m < ρ, so h_u⟨y, b⟩ = h_r⟨y, b⟩ (`historyParity_blank_const_off_gamma`):
the earlier label at b is natParity (u + ρ + 1). (5) The base connection, in T_u: q★ and ⟨y, b⟩ are curve-connected
in T_u, and the stage certificate at u (a certificate of σ_u, constant along T_u curves:
`Certificate.constant_on_connected`) gives h_u q★ = h_u⟨y, b⟩ = natParity (u + ρ + 1). (6) The first later lap
carrying q★: if q★ were not on Γ_{r+1}, (e0) would put it on Γ_{r+2}; off Γ_{u+m} for m ≤ ρ + 1, its label would be
h_{r+2} q★ = h_u q★ = natParity (u + ρ + 1) (`historyParity_blank_const_off_gamma`), while the stage certificate at
r + 2 gives its origin curve, in T_{r+2}, the origin label: h_{r+2} q★ = natParity (u + ρ + 2) (`gamma_label`,
`originIter_eq`); the two parities differ (`natParity_succ`). So q★ lies on Γ_{r+1}.
(e3) `onGamma_succ_xor_succ_succ`: the parity update at the fixed half-edge q★ over the two laps r + 1 and r + 2.
`history_label_succ` (each lap adds the origin-curve indicator `gammaParity` of the field being lapped:
`stageCertificate_eq_history`, `stageCertificate_succ_τ`, `lapLabels`): h_{r+1} q★ = h_u q★ (q★ off the origin
curves of the laps u, …, r), h_{r+2} q★ = h_{r+1} q★ + [q★ ∈ Γ_{r+1}] and h_{r+3} q★ = h_{r+2} q★ + [q★ ∈ Γ_{r+2}];
with v = r + 3, δ q★ = [q★ ∈ Γ_{r+1}] + [q★ ∈ Γ_{r+2}] (an eight-case parity table), and δ q★ = 1 leaves exactly one
of the two indicators equal to 1.
The three theorems: `topRight_cell_shares_iff_onGamma_succ` is (e2) with (e1);
`topRight_cell_onGamma_succ_xor_succ_succ` is (e3) at q★; `topRight_cell_not_shares_iff_onGamma_succ_succ` follows
from these two. Offsets are added to the variable indices only; no lap, field, visit count, label, walk, footprint,
tiling or curve is evaluated at a concrete index, and the tables are over parities only.

**Inherited, not reproved.** `firstContact_exchanged_of_gap_three` (`PlateauFirstContactVisitCount.VisitCount`);
`topRight_cell_south_support_side` (`PlateauSouthSupportSide.SouthSide`); `topRight_cell_not_connected_lower_support`
(`PlateauLowerRowSeparation.TopRightCell`); `historyParity_blank_const_off_gamma`, `labelDifference_zero_on_gamma`,
`parity_one_ne_zero` and `parity_eq_zero_of_add_eq_self` (`Bounds`); `zero_below` (`StoppedShadow`); `SinglePass`
and `FirstSinglePass` (`Contact`); `labelDifference`, `returnMask` and `labelDifference_admissible`
(plateau-separation shadow module); `AdmissibleChange` with its field `arc_constant`,
`AdmissibleChange.constant_on_connected` and `changeMask` (`AdmissibleChange`); `historyParity` (`DecisionDomains`);
`parity_zero_add` (`Decision`); `stageCertificate_eq_history` (`History`); `stageCertificate_succ_τ`
(`ContactParity`); `Certificate`, `Certificate.constant_on_connected` and `Certificate.label_arcEntry`
(`Certificate`); `Certificate.gamma_label`, `Certificate.flip_law_fst`, `Certificate.flip_law_snd` and
`parity_double` (`Propagation`); `OnGamma`, `onGamma_arcEntry`, `visitCount`, `visitCount_one_iff`, `lapLabels`,
`gammaParity`, `gammaParity_of`, `gammaParity_of_not`, `Exchanged`, `tiling_lap_of_not` and `not_exchanged_of_zero`
(`Lap`); `AttachedAt`, `OnCompanion`, `GammaCell`, `gammaCell_iff` and `onGamma_lap_confined` (`Companions`);
`connected_iff_of_agree` (`ContactPersistence`); `CurveConnected` and `curve_equivalence` (`TilingConnectivity`);
`blank`, `blank_blockAligned`, `BlockAligned.finiteRotorSupport`, `returnTime`, `stageCertificate` and
`lapIter_succ'` (`Returns`); `walkFootprint` (`NonRepetition`); `BlankReturnDataEq` (`ReturnDataBridge`); `lapIter`,
`originIter`, `natParity`, `originIter_eq` and `natParity_succ` (`Transport`); `tiling`, `entryPair`, `arcEntry`,
`arcEntry_mem`, `arcEntry_pair`, `arcEntry_entry` and `entry_iff_pair` (`Symbols`); `oddColour` and `Tile.mate`
(`TruchetTiles`).

**Proved again, privately.** From `PlateauSouthSupportSide.SharedBaseCurve`, whose helpers are private, the six
helpers `arcEntry_label_eq` (its line 94), `changeMask_of_sides_ne` (102), `onCompanion_of_onGamma_next` (153),
`component_cell_unvisited` (166), `component_tile_agree` (182) and `connection_transfer` (200), each with its
statement and proof unchanged; `onGamma_succ_or_succ_succ` adapts that module's `onGamma_next_lap` (126) to the gap 3,
with two outcomes in its conclusion. `history_label_succ` states the one-lap label update that the proof of
`historyParity_blank_const_off_gamma` (`Bounds`) holds as a local step.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists, and it does not decide which of Γ_{r+1} and Γ_{r+2} carries q★. Every helper
is private.

**Still open, and outside this module.** The existence of an actual pair with these hypotheses; which of the two
alternatives occurs; every gap larger than v = u + ρ + 3 (the full strict-gap question stays open); base anchors,
terminal pairs and reachability.
-/

namespace TurmiteLean.Highways.PlateauFirstContactVisitCount
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Model `SharedBaseCurve.lean:94`, unchanged: an admissible δ takes one value on each tile arc (`arc_constant`). -/
private theorem arcEntry_label_eq {σ : SymbolField} {V : Cell → Bool} {δ : Labels} (hδ : AdmissibleChange σ V δ)
    (x : Cell) (s : Side) : δ ⟨x, arcEntry (oddColour x) (tiling σ x) s⟩ = δ ⟨x, s⟩ := by
  rcases arcEntry_mem (oddColour x) (tiling σ x) s with e | e
  · rw [e]
  · rw [e]
    exact hδ.arc_constant ⟨x, s⟩

/-- Model `SharedBaseCurve.lean:102`, unchanged: two sides of a cell with different admissible δ put it in the mask. -/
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

/-- Step (e1), model `SharedBaseCurve.lean:153`, unchanged: a δ = 1 half-edge of Γ_{u+ρ+1} lies on a companion. -/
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

/-- Step (e1), model `SharedBaseCurve.lean:166`, unchanged: no cell of the T_u curve of q is visited below u + ρ. -/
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

/-- Step (e1), model `SharedBaseCurve.lean:182`, unchanged: such a cell has one tile in T_{u+k} (k ≤ ρ) and in T_u. -/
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

/-- Step (e1), model `SharedBaseCurve.lean:200`, unchanged: a T_{u+ρ} connection to q is a T_u connection from q. -/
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

/-- Step (e1), no gap equality: if ⟨c, south⟩ lies on Γ_{u+ρ+1}, a first-contact cell in a row ≥ 0 shares its curve. -/
private theorem shares_of_onGamma_succ (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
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
  -- δ = 1 at the south side of the prescribed cell
  have hq : labelDifference u v ⟨c, Side.south⟩ = 1 :=
    PlateauSouthSupportSide.topRight_cell_south_support_side u v hu hv huv h c hc
  -- an attachment site y of the lap u + ρ and a side b connected to the south side of c in T_{u+ρ}
  obtain ⟨y, b, ⟨hy₁, -, -⟩, hyq⟩ := onCompanion_of_onGamma_next u v ρ hu hv h hρ ⟨c, Side.south⟩ hq hg
  -- the whole-component tile agreement, and the transfer of the attachment connection to T_u
  have hconn := connection_transfer u v ρ hu hv h hρ ⟨c, Side.south⟩ hq ⟨y, b⟩ hyq
  -- δ = 1 at ⟨y, b⟩ and δ = 0 at a side of y on the origin curve of the lap u + ρ: y is in the mask
  have hδ := labelDifference_admissible u v hu hv h
  have hb : labelDifference u v ⟨y, b⟩ = 1 := (hδ.constant_on_connected hconn).symm.trans hq
  obtain ⟨s₀, hs₀⟩ := (gammaCell_iff (lapIter (u + ρ) Parity.blank) y).mpr
    (Nat.lt_of_lt_of_eq Nat.zero_lt_one hy₁.symm)
  have h₀ := labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl ρ) ⟨y, s₀⟩ hs₀
  have hmask : returnMask u v y := changeMask_of_sides_ne hδ y b s₀ (by rw [hb, h₀]; exact parity_one_ne_zero)
  -- the lower-row separation at s = Side.south puts y in a row ≥ 0
  have hrow : 0 ≤ y.2 := by
    apply Classical.byContradiction
    intro hneg
    exact PlateauLowerRowSeparation.topRight_cell_not_connected_lower_support u v hu hv huv h c hc y
      (by omega) b hb Side.south hconn
  exact ⟨y, b, ⟨hmask, hy₁⟩, hrow, hb, hconn⟩

/-- The one-lap update of the actual label: the label at m + 1 is the label at m plus the indicator of Γ_m. -/
private theorem history_label_succ (m : Nat) (p : LatticeHalfEdge) :
    historyParity Parity.blank blank_blockAligned (m + 1) p =
      historyParity Parity.blank blank_blockAligned m p + gammaParity (lapIter m Parity.blank) p := by
  have h1 : (stageCertificate Parity.blank blank_blockAligned (m + 1)).τ p =
      historyParity Parity.blank blank_blockAligned (m + 1) p :=
    stageCertificate_eq_history Parity.blank blank_blockAligned (m + 1) p
  have h0 : (stageCertificate Parity.blank blank_blockAligned m).τ p =
      historyParity Parity.blank blank_blockAligned m p :=
    stageCertificate_eq_history Parity.blank blank_blockAligned m p
  rw [← h1, ← h0]
  exact stageCertificate_succ_τ Parity.blank blank_blockAligned m p

/-- Step (e0): at v = u + ρ + 3 a half-edge with δ = 1 lies on Γ_{u+ρ+1} or on Γ_{u+ρ+2}. -/
private theorem onGamma_succ_or_succ_succ (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) :
    OnGamma (lapIter (u + ρ + 1) Parity.blank) q ∨ OnGamma (lapIter (u + ρ + 2) Parity.blank) q := by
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
  · -- only r + 1 and r + 2 lie strictly between r and v
    rcases (show u + m = u + ρ + 1 ∨ u + m = u + ρ + 2 by omega) with e | e
    · rw [e] at hg
      exact Or.inl hg
    · rw [e] at hg
      exact Or.inr hg
  · exfalso
    have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ m hge q hg
    rw [hq] at hz
    exact parity_one_ne_zero hz

/-- Step (e3): at v = u + ρ + 3 a half-edge with δ = 1 lies on exactly one of Γ_{u+ρ+1} and Γ_{u+ρ+2}. -/
private theorem onGamma_succ_xor_succ_succ (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) :
    (OnGamma (lapIter (u + ρ + 1) Parity.blank) q ∧ ¬ OnGamma (lapIter (u + ρ + 2) Parity.blank) q) ∨
      (¬ OnGamma (lapIter (u + ρ + 1) Parity.blank) q ∧ OnGamma (lapIter (u + ρ + 2) Parity.blank) q) := by
  -- the laps u, …, u + ρ do not carry q
  have hoff : ∀ m, m < ρ + 1 → ¬ OnGamma (lapIter (u + m) Parity.blank) q := by
    intro m hm hg
    have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ m (Nat.le_of_lt_succ hm) q hg
    rw [hq] at hz
    exact parity_one_ne_zero hz
  -- the label of q: unchanged up to u + ρ + 1, then updated by the laps u + ρ + 1 and u + ρ + 2
  have h1 := historyParity_blank_const_off_gamma u (ρ + 1) q hoff
  rw [← Nat.add_assoc] at h1
  have h2 := history_label_succ (u + ρ + 1) q
  have h3 := history_label_succ (u + ρ + 1 + 1) q
  have ev : v = u + ρ + 1 + 1 + 1 := by omega
  have hd : labelDifference u v q =
      gammaParity (lapIter (u + ρ + 1) Parity.blank) q + gammaParity (lapIter (u + ρ + 1 + 1) Parity.blank) q := by
    show historyParity Parity.blank blank_blockAligned u q + historyParity Parity.blank blank_blockAligned v q = _
    rw [ev, h3, h2, h1]
    generalize historyParity Parity.blank blank_blockAligned u q = a
    generalize gammaParity (lapIter (u + ρ + 1) Parity.blank) q = g₁
    generalize gammaParity (lapIter (u + ρ + 1 + 1) Parity.blank) q = g₂
    revert a g₁ g₂
    decide
  have e₂ : u + ρ + 2 = u + ρ + 1 + 1 := by omega
  rw [e₂]
  rw [hd] at hq
  by_cases g₁ : OnGamma (lapIter (u + ρ + 1) Parity.blank) q <;>
    by_cases g₂ : OnGamma (lapIter (u + ρ + 1 + 1) Parity.blank) q
  · rw [gammaParity_of _ _ g₁, gammaParity_of _ _ g₂] at hq
    exact absurd hq (by decide)
  · exact Or.inl ⟨g₁, g₂⟩
  · exact Or.inr ⟨g₁, g₂⟩
  · rw [gammaParity_of_not _ _ g₁, gammaParity_of_not _ _ g₂] at hq
    exact absurd hq (by decide)

/-- Step (e2), the flip law (`flip_law_fst`, `flip_law_snd`): an exchanged single site's side off Γ has label o + 1. -/
private theorem flip_label_off_gamma {σ : SymbolField} {V : Cell → Bool} {o : Parity} (C : Certificate σ V o)
    (x : Cell) (s : Side) (hc : visitCount σ x = 1) (hx : Exchanged σ x) (hs : ¬ OnGamma σ ⟨x, s⟩) :
    C.τ ⟨x, s⟩ = o + 1 := by
  have hs' : ¬ OnGamma σ ⟨x, arcEntry (oddColour x) (tiling σ x) s⟩ :=
    fun hg => hs ((onGamma_arcEntry σ x s).mp hg)
  rw [C.label_arcEntry x s]
  rcases (visitCount_one_iff σ x).mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases (entry_iff_pair (oddColour x) _).mp (arcEntry_entry (oddColour x) (tiling σ x) s) with e | e
    · rw [e] at hs'
      exact absurd h1 hs'
    · rw [e]
      exact (C.flip_law_fst x h1 h2).mp hx
  · rcases (entry_iff_pair (oddColour x) _).mp (arcEntry_entry (oddColour x) (tiling σ x) s) with e | e
    · rw [e]
      exact (C.flip_law_snd x h1 h2).mp hx
    · rw [e] at hs'
      exact absurd h2 hs'

/-- Step (e2): at v = u + ρ + 3 a T_u curve shared with a first-contact cell through δ = 1 puts q on Γ_{u+ρ+1}. -/
private theorem onGamma_succ_of_shares (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (y : Cell) (b : Side) (hy : SinglePass u v ρ y)
    (hb : labelDifference u v ⟨y, b⟩ = 1) (hconn : (tiling (lapIter u Parity.blank)).CurveConnected q ⟨y, b⟩) :
    OnGamma (lapIter (u + ρ + 1) Parity.blank) q := by
  -- (1) the visit-count result at the sharing contact: the lap u + ρ exchanges y
  have hx : Exchanged (lapIter (u + ρ) Parity.blank) y :=
    firstContact_exchanged_of_gap_three u v ρ hu hv huv h hρ hgap y hy
  -- (2) the support side b is off the origin curves of the laps u, …, u + ρ
  have hoffb : ∀ m, m ≤ ρ → ¬ OnGamma (lapIter (u + m) Parity.blank) ⟨y, b⟩ := by
    intro m hm hg
    have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ m hm ⟨y, b⟩ hg
    rw [hb] at hz
    exact parity_one_ne_zero hz
  -- (3) the label of b read at the return index u + ρ, from the stage certificate at u + ρ: the flip law
  have hr : historyParity Parity.blank blank_blockAligned (u + ρ) ⟨y, b⟩ = originIter (u + ρ) 0 + 1 :=
    (stageCertificate_eq_history Parity.blank blank_blockAligned (u + ρ) ⟨y, b⟩).symm.trans
      (flip_label_off_gamma (stageCertificate Parity.blank blank_blockAligned (u + ρ)) y b hy.2 hx
        (hoffb ρ (Nat.le_refl ρ)))
  -- (4) the label of b read at the return index u: constant over the laps u, …, u + ρ − 1
  have hub : historyParity Parity.blank blank_blockAligned u ⟨y, b⟩ = natParity (u + ρ + 1) := by
    have hc := historyParity_blank_const_off_gamma u ρ ⟨y, b⟩ (fun m hm => hoffb m (Nat.le_of_lt hm))
    rw [← hc, hr, originIter_eq, parity_zero_add, natParity_succ]
  -- (5) the base connection, in T_u, through the stage certificate at u: the same label at q
  have huq : historyParity Parity.blank blank_blockAligned u q = natParity (u + ρ + 1) := by
    have e : historyParity Parity.blank blank_blockAligned u q =
        historyParity Parity.blank blank_blockAligned u ⟨y, b⟩ :=
      (stageCertificate_eq_history Parity.blank blank_blockAligned u q).symm.trans
        (((stageCertificate Parity.blank blank_blockAligned u).constant_on_connected hconn).trans
          (stageCertificate_eq_history Parity.blank blank_blockAligned u ⟨y, b⟩))
    rw [e]
    exact hub
  -- (6) the first later lap carrying q has the parity of that label: it is not the lap u + ρ + 2
  apply Classical.byContradiction
  intro g₁
  have g₂ : OnGamma (lapIter (u + ρ + 2) Parity.blank) q := by
    rcases onGamma_succ_or_succ_succ u v ρ hu hv huv h hρ hgap q hq with g | g
    · exact absurd g g₁
    · exact g
  have hoffq : ∀ m, m < ρ + 2 → ¬ OnGamma (lapIter (u + m) Parity.blank) q := by
    intro m hm hg
    rcases Nat.lt_or_ge ρ m with hlt | hge
    · have e : u + m = u + ρ + 1 := by omega
      rw [e] at hg
      exact g₁ hg
    · have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ m hge q hg
      rw [hq] at hz
      exact parity_one_ne_zero hz
  have hc₂ := historyParity_blank_const_off_gamma u (ρ + 2) q hoffq
  rw [← Nat.add_assoc] at hc₂
  have hl : historyParity Parity.blank blank_blockAligned (u + ρ + 2) q = originIter (u + ρ + 2) 0 :=
    (stageCertificate_eq_history Parity.blank blank_blockAligned (u + ρ + 2) q).symm.trans
      ((stageCertificate Parity.blank blank_blockAligned (u + ρ + 2)).gamma_label g₂)
  have e₂ : u + ρ + 2 = u + ρ + 1 + 1 := by omega
  rw [hc₂, huq, originIter_eq, parity_zero_add, e₂, natParity_succ (u + ρ + 1)] at hl
  exact parity_one_ne_zero (parity_eq_zero_of_add_eq_self _ _ hl.symm)

/-- **At v = u + ρ + 3, sharing holds exactly when the south side of the prescribed top-right cell lies on the origin
curve of the lap u + ρ + 1.** For odd return indices `u < v` of the blank start with equal return data, least
single-pass offset ρ and `v = u + ρ + 3`, let `c` be a top-right cell of the half-open walk footprint of the times
t u, …, t v − 1, where t i is `returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`. Then some cell `y` of
the return mask passed exactly once by the lap at u + ρ, in a row ≥ 0, has a side `b` with label difference 1 whose
half-edge is curve-connected to the south side of `c` in the tiling of the stage field at `u`, if and only if that
south side lies on the origin curve of the stage field at u + ρ + 1. -/
theorem topRight_cell_shares_iff_onGamma_succ (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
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
      OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩) := by
  -- δ = 1 at the south side of the prescribed cell
  have hq : labelDifference u v ⟨c, Side.south⟩ = 1 :=
    PlateauSouthSupportSide.topRight_cell_south_support_side u v hu hv huv h c hc
  constructor
  · -- (e2) from sharing to the next lap
    rintro ⟨y, b, hy, -, hb, hconn⟩
    exact onGamma_succ_of_shares u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hq y b hy hb hconn
  · -- (e1) from the next lap to sharing
    intro hg
    exact shares_of_onGamma_succ u v ρ hu hv huv h hρ c hc hg

/-- **At v = u + ρ + 3, sharing fails exactly when the south side of the prescribed top-right cell lies on the origin
curve of the lap u + ρ + 2.** Under the hypotheses of the previous theorem, no cell `y` of the return mask passed
exactly once by the lap at u + ρ, in a row ≥ 0, has a side `b` with label difference 1 whose half-edge is
curve-connected to the south side of `c` in the tiling of the stage field at `u`, if and only if that south side lies
on the origin curve of the stage field at u + ρ + 2. -/
theorem topRight_cell_not_shares_iff_onGamma_succ_succ (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    (¬ (∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
        (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩) ↔
      OnGamma (lapIter (u + ρ + 2) Parity.blank) ⟨c, Side.south⟩) := by
  have hq : labelDifference u v ⟨c, Side.south⟩ = 1 :=
    PlateauSouthSupportSide.topRight_cell_south_support_side u v hu hv huv h c hc
  -- the equivalence for the lap u + ρ + 1, then the exclusive alternatives (e3)
  rw [topRight_cell_shares_iff_onGamma_succ u v ρ hu hv huv h hρ hgap c hc]
  rcases onGamma_succ_xor_succ_succ u v ρ hu hv h hρ hgap ⟨c, Side.south⟩ hq with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
  · exact ⟨fun n => absurd g₁ n, fun g => absurd g g₂⟩
  · exact ⟨fun _ => g₂, fun _ => g₁⟩

/-- **At v = u + ρ + 3 the south side of the prescribed top-right cell lies on exactly one of the origin curves of the
laps u + ρ + 1 and u + ρ + 2.** Under the hypotheses of the two previous theorems, the south side of `c` lies on the
origin curve of the stage field at u + ρ + 1 and not on that at u + ρ + 2, or on the origin curve at u + ρ + 2 and not
on that at u + ρ + 1. Which of the two alternatives occurs is not decided here. -/
theorem topRight_cell_onGamma_succ_xor_succ_succ (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    (OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩ ∧
        ¬ OnGamma (lapIter (u + ρ + 2) Parity.blank) ⟨c, Side.south⟩) ∨
      (¬ OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩ ∧
        OnGamma (lapIter (u + ρ + 2) Parity.blank) ⟨c, Side.south⟩) := by
  -- (e3) at q★ = ⟨c, Side.south⟩, where δ = 1
  have hq : labelDifference u v ⟨c, Side.south⟩ = 1 :=
    PlateauSouthSupportSide.topRight_cell_south_support_side u v hu hv huv h c hc
  exact onGamma_succ_xor_succ_succ u v ρ hu hv h hρ hgap ⟨c, Side.south⟩ hq

#print axioms topRight_cell_shares_iff_onGamma_succ
#print axioms topRight_cell_not_shares_iff_onGamma_succ_succ
#print axioms topRight_cell_onGamma_succ_xor_succ_succ

end TurmiteLean.Highways.PlateauFirstContactVisitCount
