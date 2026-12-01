import TurmiteLean.Highways.PlateauFirstContact.Bounds
import TurmiteLean.Parity.DecisionDomains

/-!
# The two arcs at a mask cell before the first single pass (new module)

New in the M2 milestone of 2026-12-01 that formalises F2 and F3 of section B9 of
`docs/m2_verifier_repair_terminal_contact_report.md`; this module formalises F2, with the report's F1 as a private
helper. It changes no existing module, definition or theorem statement. It imports
`TurmiteLean.Highways.PlateauFirstContact.Bounds` (and through it the stopped shadow and `Contact` of the
first-single-pass milestone and the plateau-separation shadow module) and `TurmiteLean.Parity.DecisionDomains`.

**Setting.** For return indices `u` and `v` of the blank start write σ_r = `lapIter r Parity.blank`,
h_r = `historyParity Parity.blank blank_blockAligned r` (the actual crossing parity at the r-th return),
δ = `labelDifference u v` = h_u + h_v (the ORIGINAL returns) and M = `returnMask u v`, and let ρ be the least
single-pass offset (`FirstSinglePass u v ρ`).

**What is proved.**
* `returnMask_arcs_before_firstSinglePass` (F2): for odd `u` and `v` with `BlankReturnDataEq u v` and
  `FirstSinglePass u v ρ`, every offset `k < ρ` (`k = 0` included), every cell `x` of M and every side `s` such that
  the half-edge ⟨x, s⟩ lies on a companion attached by the lap at `u + k` (the actual companion, in the tiling of
  σ_{u+k}): δ ⟨x, s⟩ = 0; the actual label at the original return `u` is h_u ⟨x, s⟩ = `natParity k`; and
  δ ⟨x, b⟩ = 1 at every side `b` with `b ≠ s` and `b` not the mate of `s` in the tiling of σ_{u+k} at `x`. Both
  differences compare the original returns `u` and `v`. No order between `u` and `v` is assumed, and no failure of
  the two-step slide.
* Private helper `companion_history_label` (the report's F1): at every return index `r` of the blank start, a
  half-edge on a companion attached by the lap at `r` (in the tiling of σ_r) has actual label
  h_r = `natParity (r + 1)`.
* Private helper `originIter_zero_of_even`: the origin label of the stage certificate at an even return index is 0
  (the library names only the odd case, `originIter_odd`).
* Private helper `changeMask_other_arc_eq_one`: for a label change constant on the tile arcs of a tiling, at a cell
  of its toggle mask, a side on the other arc from a side carrying the change 0 carries the change 1.

**How (the commission's route).** The stopped shadow (`field_shadow_upto`) and `zero_below` identify the companion
at the offset `k` in both histories (`onCompanion_toggleOn`). F1 at `u + k` and at `v + k`, two indices of equal
parity, gives equal labels there, so the label difference of `u + k` and `v + k` vanishes on ⟨x, s⟩, and
`labelDifference_shift` makes this δ ⟨x, s⟩ = 0. The cell `x` is untouched by the laps at `u`, …, `u + k − 1`
(`zero_below`), so `historyParity_blank_const_off_gamma` carries the label at `u + k` back to `u`, where
`natParity (u + k + 1) = natParity k` because `u` is odd. At `x`, `iter_tile` identifies the tile of σ_{u+k} with
the tile of σ_u; admissibility (`labelDifference_admissible`) makes δ constant on the tile arcs of σ_u; membership in
M (`changeMask`: the two entry sides, one per arc, carry different values of δ) gives the other arc the value 1. The
argument uses only the selected arc at this offset.

**Inherited, not reproved.** `FirstSinglePass` (`Contact`); `field_shadow_upto`, `zero_below` and
`labelDifference_shift` (`StoppedShadow`); `historyParity_blank_const_off_gamma` (`Bounds`); the definitions
`labelDifference` and `returnMask` and the theorem `labelDifference_admissible` (plateau-separation shadow module);
`historyParity`, `originIter_odd` and `lapIter_add` (`DecisionDomains`); `stageCertificate`, `blank` and
`blank_blockAligned` (`Returns`); `stageCertificate_eq_history` (`History`); `Certificate.companion_label`,
`Certificate.fossil_label` and `parity_zero_add` (`Decision`); `Certificate.castOrigin` and
`Certificate.constant_on_connected` (`Certificate`); `originIter_eq`, `natParity`, `lapIter`, `UntouchedDuring`,
`untouched_iff` and `iter_tile` (`Transport`); `AttachedAt` and `OnCompanion` (`Companions`); `toggleOn` and
`onCompanion_toggleOn` (`ComponentToggle`); `AdmissibleChange` and `changeMask` (`AdmissibleChange`); `arcEntry_mem`,
`arcEntry_pair` and `parity_cases` (`Symbols`); `parity_double` (`Propagation`); `BlankReturnDataEq`
(`ReturnDataBridge`).

**F2 is CONDITIONAL on a collision**: it assumes `u % 2 = 1`, `v % 2 = 1`, `BlankReturnDataEq u v` and
`FirstSinglePass u v ρ`. The exceptions are the three private helpers, which assume no collision: F1 holds at every
return index of the blank start, the origin cast is arithmetic on the index, and the arc helper concerns an arbitrary
symbol field and label change.

**Still open, and outside this milestone.** Whether any collision exists, odd blank-return injectivity and
determination remain open; nothing here says that a collision exists or that none exists. F2 is a conditional local
result. Outside this milestone: the component K obstruction and the shared-anchor-E audit. Offsets are added to the
variable indices `u`, `v` and `r` only; no stage is evaluated at a concrete index.
-/

namespace TurmiteLean.Highways.PlateauSlideFailure
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Private helper (no collision hypothesis): the origin label of the stage certificate at an even return index is 0
(`originIter_eq`; the library names only the odd case, `originIter_odd`). -/
private theorem originIter_zero_of_even (r : Nat) (hr : r % 2 = 0) : originIter r 0 = 0 := by
  rw [originIter_eq, parity_zero_add]
  exact Fin.ext hr

/-- Private helper, the report's F1 (no collision hypothesis): at every return index `r` of the blank start, a
half-edge on a companion attached by the lap at `r` has actual label `natParity (r + 1)`. The stage certificate at
`r` carries the actual labels (`stageCertificate_eq_history`) and has origin label `originIter r 0`; at the site of
the companion, `companion_label` (odd `r`, origin label 1: label 0) or `fossil_label` (even `r`, origin label 0:
label 1) gives the label of the site's other arc, and `constant_on_connected` carries it along the companion. -/
private theorem companion_history_label (r : Nat) (p : LatticeHalfEdge)
    (hp : OnCompanion (lapIter r Parity.blank) p) :
    historyParity Parity.blank blank_blockAligned r p = natParity (r + 1) := by
  obtain ⟨y, w, ⟨hc, hx, hw⟩, hconn⟩ := hp
  have hhist : (stageCertificate Parity.blank blank_blockAligned r).τ p =
      historyParity Parity.blank blank_blockAligned r p :=
    stageCertificate_eq_history Parity.blank blank_blockAligned r p
  have hconst : (stageCertificate Parity.blank blank_blockAligned r).τ ⟨y, w⟩ =
      (stageCertificate Parity.blank blank_blockAligned r).τ p :=
    (stageCertificate Parity.blank blank_blockAligned r).constant_on_connected hconn
  rw [← hhist, ← hconst]
  rcases (show r % 2 = 0 ∨ r % 2 = 1 by omega) with he | ho
  · have hl : (stageCertificate Parity.blank blank_blockAligned r).τ ⟨y, w⟩ = 1 :=
      ((stageCertificate Parity.blank blank_blockAligned r).castOrigin
        (originIter_zero_of_even r he)).fossil_label y hc hx w hw
    rw [hl]
    exact (Fin.ext (show (r + 1) % 2 = 1 by omega) : natParity (r + 1) = 1).symm
  · have hl : (stageCertificate Parity.blank blank_blockAligned r).τ ⟨y, w⟩ = 0 :=
      ((stageCertificate Parity.blank blank_blockAligned r).castOrigin
        (originIter_odd r ho)).companion_label y hc hx w hw
    rw [hl]
    exact (Fin.ext (show (r + 1) % 2 = 0 by omega) : natParity (r + 1) = 0).symm

/-- Private helper (no collision hypothesis): for a label change δ constant on the tile arcs of `tiling σ`, at a
cell `x` of its toggle mask, a side `b` on the other arc from `s` (`b ≠ s`, and `b` is not the mate of `s`) carries
the change 1 when `s` carries 0. Each side carries the change of the entry side of its arc (`arcEntry_mem`), the two
arcs carry the two entry sides (`arcEntry_pair`), and these differ on the mask. -/
private theorem changeMask_other_arc_eq_one (σ : SymbolField) (δ : Labels) (x : Cell) (s b : Side)
    (harc : ∀ q : LatticeHalfEdge, δ ((tiling σ).internal q) = δ q) (hM : changeMask δ x)
    (hb : b ≠ s) (hm : b ≠ (tiling σ x).mate s) (hs : δ ⟨x, s⟩ = 0) : δ ⟨x, b⟩ = 1 := by
  have rep : ∀ t : Side, δ ⟨x, t⟩ = δ ⟨x, arcEntry (oddColour x) (tiling σ x) t⟩ := by
    intro t
    rcases arcEntry_mem (oddColour x) (tiling σ x) t with e | e
    · rw [e]
    · rw [e]
      exact (harc ⟨x, t⟩).symm
  have hne : δ ⟨x, s⟩ ≠ δ ⟨x, b⟩ := by
    rw [rep s, rep b]
    rcases arcEntry_pair (oddColour x) (tiling σ x) s b hb hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      exact hM
    · rw [e1, e2]
      exact fun heq => hM heq.symm
  rw [hs] at hne
  rcases parity_cases (δ ⟨x, b⟩) with h0 | h1
  · exact absurd h0.symm hne
  · exact h1

/-- **F2 of section B9: the two arcs at a mask cell before the first single pass.** Take odd returns `u` and `v` of
the blank start with equal data and least single-pass offset `ρ`, an offset `k < ρ` (`k = 0` included), a cell `x`
of the return mask of `u` and `v`, and a side `s` such that the half-edge ⟨x, s⟩ lies on a companion attached by the
lap at `u + k`. Then the label difference of the original returns `u` and `v` is 0 at ⟨x, s⟩; the actual label at
the original return `u` there is the parity of `k`; and the label difference of `u` and `v` is 1 at every side `b`
of `x` on the other arc, that is, every `b` that is neither `s` nor the mate of `s` in the tiling at `u + k`. -/
theorem returnMask_arcs_before_firstSinglePass (u v ρ k : Nat) (x : Cell) (s : Side)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v ρ) (hk : k < ρ) (hx : returnMask u v x)
    (hs : OnCompanion (lapIter (u + k) Parity.blank) ⟨x, s⟩) :
    labelDifference u v ⟨x, s⟩ = 0 ∧
      historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ = natParity k ∧
      (∀ b : Side, b ≠ s →
        b ≠ (tiling (lapIter (u + k) Parity.blank) x).mate s →
        labelDifference u v ⟨x, b⟩ = 1) := by
  -- The stopped shadow at the offset k, and no mask cell touched by the lap at u + k.
  have hfield : lapIter (v + k) Parity.blank = toggleOn (lapIter (u + k) Parity.blank) (returnMask u v) :=
    field_shadow_upto u v ρ hu hv h hρ k (Nat.le_of_lt hk)
  have hzero : ∀ y, returnMask u v y → visitCount (lapIter (u + k) Parity.blank) y = 0 :=
    zero_below u v ρ hu hv h hρ k hk
  -- The companion at the offset k is a companion in both histories.
  have hsv : OnCompanion (lapIter (v + k) Parity.blank) ⟨x, s⟩ := by
    rw [hfield, onCompanion_toggleOn (lapIter (u + k) Parity.blank) (returnMask u v) hzero]
    exact hs
  -- F1 at u + k and at v + k; the two indices have the same parity.
  have lu : historyParity Parity.blank blank_blockAligned (u + k) ⟨x, s⟩ = natParity (u + k + 1) :=
    companion_history_label (u + k) ⟨x, s⟩ hs
  have lv : historyParity Parity.blank blank_blockAligned (v + k) ⟨x, s⟩ = natParity (v + k + 1) :=
    companion_history_label (v + k) ⟨x, s⟩ hsv
  have np : natParity (u + k + 1) = natParity (v + k + 1) :=
    Fin.ext (show (u + k + 1) % 2 = (v + k + 1) % 2 by omega)
  -- The label difference of the original returns vanishes on the selected half-edge (`labelDifference_shift`).
  have d0 : labelDifference u v ⟨x, s⟩ = 0 := by
    rw [← labelDifference_shift u v ρ hu hv h hρ k (by omega)]
    show historyParity Parity.blank blank_blockAligned (u + k) ⟨x, s⟩ +
        historyParity Parity.blank blank_blockAligned (v + k) ⟨x, s⟩ = 0
    rw [lu, lv, np]
    exact parity_double _
  -- The cell x is untouched by the laps at u, ..., u + k - 1.
  have hunt : ∀ m, m < k → visitCount (lapIter (u + m) Parity.blank) x = 0 :=
    fun m hm => zero_below u v ρ hu hv h hρ m (by omega) x hx
  -- The label at u + k carried back over the untouched laps to the original return u.
  have hoff : ∀ m, m < k → ¬ OnGamma (lapIter (u + m) Parity.blank) ⟨x, s⟩ :=
    fun m hm => (untouched_iff (lapIter (u + m) Parity.blank) x).mp (hunt m hm) s
  have hback : historyParity Parity.blank blank_blockAligned (u + k) ⟨x, s⟩ =
      historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ :=
    historyParity_blank_const_off_gamma u k ⟨x, s⟩ hoff
  have h1 : historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ = natParity k := by
    rw [← hback, lu]
    exact Fin.ext (show (u + k + 1) % 2 = k % 2 by omega)
  -- The tile of x at u + k is its tile at u (`iter_tile`).
  have hdur : UntouchedDuring (lapIter u Parity.blank) k x := by
    intro m hm
    show visitCount (lapIter m (lapIter u Parity.blank)) x = 0
    rw [← lapIter_add u m Parity.blank]
    exact hunt m hm
  have htile : tiling (lapIter (u + k) Parity.blank) x = tiling (lapIter u Parity.blank) x := by
    rw [lapIter_add u k Parity.blank]
    exact iter_tile k x hdur
  -- Admissibility and membership in the mask give the other arc the value 1.
  refine ⟨d0, h1, ?_⟩
  intro b hb hm
  rw [htile] at hm
  exact changeMask_other_arc_eq_one (lapIter u Parity.blank) (labelDifference u v) x s b
    (labelDifference_admissible u v hu hv h).arc_constant hx hb hm d0

#print axioms returnMask_arcs_before_firstSinglePass

end TurmiteLean.Highways.PlateauSlideFailure
