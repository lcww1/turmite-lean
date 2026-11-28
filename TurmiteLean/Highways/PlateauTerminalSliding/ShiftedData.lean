import TurmiteLean.Highways.PlateauFirstContact.StoppedShadow
import TurmiteLean.Parity.ChangeClassification
import TurmiteLean.Parity.DecisionDomains

/-!
# The complete data of the shifted pairs before the break (new module)

New in the M2 plateau terminal-sliding milestone of 2026-11-27; it changes no existing module, definition or theorem
statement. It imports `TurmiteLean.Highways.PlateauFirstContact.StoppedShadow` (the stopped shadow of the
first-single-pass milestone, and through it `Contact`), and the Parity modules `ChangeClassification` (the dependent
π field) and `DecisionDomains` (`K2`); no plateau geometry and no contact bound.

**Setting.** For return indices `i` and `j` of the blank start write σ_r = `lapIter r Parity.blank`,
V_r = `visitedIter r Parity.blank emptyVisited`, R_r = `stageRecord σ_r V_r` and M = `returnMask i j`, and let τ be
the least single-pass offset (`FirstSinglePass i j τ`). The shifted pair at offset `k` is (i + k, j + k).
Timestamps, as fixed by `stageRecord` (ten fields): the record R_r stores, for the lap at r, the origin-curve arcs,
the visit counts, the exchange decisions (F0) and the arcs of the attached companions; for the lap at r + 1 the same
four items (its exchange decisions are F1); the visited set V_r on the record's own N domain; and the symbol parity π
of the stage at r on the cells of the companions attached by the lap at r + 1 that lie off both origin curves.
`CompanionCell σ_r x` says that the cell x lies on a companion attached by the lap at r.

**What is proved.**
* `shifted_data_iff_record`, for every k ≤ τ: `BlankReturnDataEq (i + k) (j + k)` holds exactly when
  R_{i+k} = R_{j+k}. On this range the visited sets (`visited_shadow_upto`) and the rotor fields (`field_shadow_upto`
  with `rotorOf_toggleOn`) already agree.
* `shifted_record_iff`, for every k with k + 2 ≤ τ: R_{i+k} = R_{j+k} exactly when no cell of M lies on a companion
  attached by the lap at i + k + 1. Sufficiency: `stageRecord_toggleOn`, after the field relation and the visited-set
  relation at k, with its three premises: the zero counts of M at the offsets k and k + 1 (`zero_below`) and the
  avoidance itself. Necessity: a mask cell on such a companion is off the origin curves of the laps at i + k and
  i + k + 1 (the same zero counts), hence lies in the stored π domain of BOTH records, each membership taken in its
  own record with its own visited set (`stageRecord_piDom_of`); there the two stored parities differ by the parity
  flip of the toggle (`parity_toggleOn`), while the record projection `StoredArcState.π_congr` turns an equality of
  the records into equal values.
* `shifted_data_iff`, for every k with k + 2 ≤ τ: the criterion for the complete data, both directions. It includes
  odd k, where the shifted returns are even.
* `mask_avoids_K2_iff` and `shifted_data_iff_K2`, for every k with k + 2 ≤ τ: the equivalent formulation that M
  avoids `K2 Parity.blank (i + k)` (`K2_iff`, with the zero counts of M at the offsets k and k + 1).
* `mask_companion_in_piDom`, for every k with k + 2 ≤ τ: a mask cell on a companion attached by the lap at i + k + 1
  lies in the stored π domain of R_{i+k}.
* `original_mask_avoids_K2`: at the original pair, M avoids `K2 Parity.blank i` (`returnMask_off_origin_curves`).

Helpers: `pi_ne_toggleOn` (generic), `mask_zero_lap`, `shifted_pi_ne` and `mask_K2_iff_companion`.

**Every theorem here is CONDITIONAL on a collision**: each one assumes `i % 2 = 1`, `j % 2 = 1` and
`BlankReturnDataEq i j`, and all but `original_mask_avoids_K2` also `FirstSinglePass i j τ`. The one exception is the
generic helper `pi_ne_toggleOn`, which concerns an arbitrary symbol field, cell predicate and pair of visited sets
and assumes no collision. No statement here uses an order between `i` and `j`.

**Inherited, not reproved.** From the first-single-pass milestone: `SinglePass`, `FirstSinglePass`, `zero_below`,
`field_shadow_upto`, `visited_shadow_upto`. From the plateau-separation shadow module: the definitions
`labelDifference` and `returnMask`, and `returnMask_off_origin_curves`. From the Parity modules: `stageRecord`,
`StoredArcState.π_congr`, `stageRecord_piDom_of`, `stageRecord_toggleOn`, `companionCell_lap_toggleOn`,
`lapSymbols_toggleOn`, `gammaCell_toggleOn`, `parity_toggleOn`, `rotorOf_toggleOn`, `not_gammaCell_iff`, `K2`,
`K2_iff`, `GammaCells`, `AttachedCells`, `blankReturnDataEq_iff`, `lapIter_succ'` and `parity_add_one_ne`.

**Still open, and outside this milestone.** Whether any collision exists, and determination on R, stay open;
nothing here says that a collision exists or that none exists. Not stated, not used and not claimed: persistence of
components at τ + 1, persistence of unrelated components, admissibility of the label difference at a shifted stage
from mask equality alone, reflection, a general component classification and a reachability proof. No proof here
uses component persistence, that is, a comparison of the curve connectivity of the tilings at two different offsets:
the two segments are compared offset by offset, through the toggle, which keeps the tiling. Offsets are added to the
variable indices `i` and `j` only; no stage is evaluated at a concrete index.
-/

namespace TurmiteLean.Highways.PlateauTerminalSliding
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Helper (generic, no collision hypothesis): the stored parities of a field and of its toggle differ at a toggled
cell on a companion of the next lap. For a field σ, a cell predicate T with visit count 0 in σ and in `lapSymbols σ`,
a field σ' equal to `toggleOn σ T`, any two visited sets V and V', and a cell x of T on a companion attached by the
lap of `lapSymbols σ`: x lies in the stored π domain of `stageRecord σ V` and in that of `stageRecord σ' V'` (each
membership taken in its own record), and the two stored parities at x differ. -/
theorem pi_ne_toggleOn (σ σ' : SymbolField) (T : Cell → Prop) (V V' : Cell → Bool)
    (hσ' : σ' = toggleOn σ T) (hT : ∀ y, T y → visitCount σ y = 0)
    (hT2 : ∀ y, T y → visitCount (lapSymbols σ) y = 0) (x : Cell) (hx : T x)
    (hc : CompanionCell (lapSymbols σ) x) :
    ∃ (h₁ : (stageRecord σ V).erase.PiDom x) (h₂ : (stageRecord σ' V').erase.PiDom x),
      (stageRecord σ V).π ⟨x, h₁⟩ ≠ (stageRecord σ' V').π ⟨x, h₂⟩ := by
  subst hσ'
  have h0 : ¬ GammaCell σ x := (not_gammaCell_iff σ x).mpr (hT x hx)
  have h1 : ¬ GammaCell (lapSymbols σ) x := (not_gammaCell_iff (lapSymbols σ) x).mpr (hT2 x hx)
  have hc' : CompanionCell (lapSymbols (toggleOn σ T)) x := by
    rw [companionCell_lap_toggleOn σ T hT hT2]
    exact hc
  have h0' : ¬ GammaCell (toggleOn σ T) x := by
    rw [gammaCell_toggleOn]
    exact h0
  have h1' : ¬ GammaCell (lapSymbols (toggleOn σ T)) x := by
    rw [lapSymbols_toggleOn σ T hT, gammaCell_toggleOn]
    exact h1
  refine ⟨stageRecord_piDom_of σ V x hc h0 h1, stageRecord_piDom_of (toggleOn σ T) V' x hc' h0' h1', ?_⟩
  show parity (σ x) ≠ parity (toggleOn σ T x)
  rw [parity_toggleOn, ite_eq_left hx]
  exact (parity_add_one_ne (parity (σ x))).symm

/-- Helper: no cell of the mask lies on the origin curve of the lap that follows the stage at `i + k`, for `k + 1 < τ`
(the zero count of `zero_below` at the offset `k + 1`, read through `lapIter_succ'`). -/
theorem mask_zero_lap (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k + 1 < τ → ∀ x, returnMask i j x → visitCount (lapSymbols (lapIter (i + k) Parity.blank)) x = 0 := by
  intro k hk x hx
  rw [← lapIter_succ', Nat.add_assoc]
  exact zero_below i j τ hi hj h hτ (k + 1) hk x hx

/-- Helper: the stored parities of the shifted records differ at a mask cell on a companion of the lap at
`i + k + 1`, for `k + 2 ≤ τ`. Such a cell lies in the stored π domain of the record at `i + k` and in that of the
record at `j + k` (each membership taken in its own record, with its own visited set), and the two stored parities
there differ: the field at `j + k` is the field at `i + k` toggled on the mask (`field_shadow_upto`), and the toggle
reverses the parity of a mask cell. -/
theorem shifted_pi_ne (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k + 2 ≤ τ → ∀ x, returnMask i j x → CompanionCell (lapIter (i + k + 1) Parity.blank) x →
      ∃ (h₁ : (stageRecord (lapIter (i + k) Parity.blank)
            (visitedIter (i + k) Parity.blank emptyVisited)).erase.PiDom x)
        (h₂ : (stageRecord (lapIter (j + k) Parity.blank)
            (visitedIter (j + k) Parity.blank emptyVisited)).erase.PiDom x),
        (stageRecord (lapIter (i + k) Parity.blank)
            (visitedIter (i + k) Parity.blank emptyVisited)).π ⟨x, h₁⟩ ≠
          (stageRecord (lapIter (j + k) Parity.blank)
            (visitedIter (j + k) Parity.blank emptyVisited)).π ⟨x, h₂⟩ := by
  intro k hk x hx hc
  have hc' : CompanionCell (lapSymbols (lapIter (i + k) Parity.blank)) x := by
    rw [← lapIter_succ']
    exact hc
  exact pi_ne_toggleOn (lapIter (i + k) Parity.blank) (lapIter (j + k) Parity.blank) (returnMask i j)
    (visitedIter (i + k) Parity.blank emptyVisited) (visitedIter (j + k) Parity.blank emptyVisited)
    (field_shadow_upto i j τ hi hj h hτ k (by omega)) (zero_below i j τ hi hj h hτ k (by omega))
    (mask_zero_lap i j τ hi hj h hτ k (by omega)) x hx hc'

/-- **The shifted data are the shifted records, up to τ.** For odd returns with equal data and the least single-pass
offset τ, and every offset `k ≤ τ`, the complete data of the shifted pair (i + k, j + k) are equal exactly when its two
stored records are equal: the visited sets and the rotor fields of the shifted pair already agree on this range. -/
theorem shifted_data_iff_record (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k ≤ τ →
      (BlankReturnDataEq (i + k) (j + k) ↔
        stageRecord (lapIter (i + k) Parity.blank) (visitedIter (i + k) Parity.blank emptyVisited) =
          stageRecord (lapIter (j + k) Parity.blank) (visitedIter (j + k) Parity.blank emptyVisited)) := by
  intro k hk
  constructor
  · intro hd
    exact ((blankReturnDataEq_iff (i + k) (j + k)).mp hd).2.2
  · intro hrec
    refine (blankReturnDataEq_iff (i + k) (j + k)).mpr
      ⟨(visited_shadow_upto i j τ hi hj h hτ k (Nat.le_succ_of_le hk)).symm, fun x => ?_, hrec⟩
    rw [field_shadow_upto i j τ hi hj h hτ k hk]
    exact rotorOf_toggleOn _ _ _

/-- **The record criterion before the break.** For odd returns with equal data and the least single-pass offset τ, and
every offset `k` with `k + 2 ≤ τ`, the stored records at `i + k` and `j + k` are equal exactly when no cell of the
mask lies on a companion attached by the lap at `i + k + 1`. -/
theorem shifted_record_iff (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k + 2 ≤ τ →
      (stageRecord (lapIter (i + k) Parity.blank) (visitedIter (i + k) Parity.blank emptyVisited) =
          stageRecord (lapIter (j + k) Parity.blank) (visitedIter (j + k) Parity.blank emptyVisited) ↔
        ∀ x, returnMask i j x → ¬ CompanionCell (lapIter (i + k + 1) Parity.blank) x) := by
  intro k hk
  constructor
  · intro hrec x hx hc
    obtain ⟨h₁, h₂, hne⟩ := shifted_pi_ne i j τ hi hj h hτ k hk x hx hc
    exact hne (StoredArcState.π_congr hrec x h₁ h₂)
  · intro hav
    have hPi : ∀ x, CompanionCell (lapSymbols (lapIter (i + k) Parity.blank)) x → ¬ returnMask i j x := by
      intro x hc hx
      apply hav x hx
      rw [lapIter_succ']
      exact hc
    rw [field_shadow_upto i j τ hi hj h hτ k (by omega), visited_shadow_upto i j τ hi hj h hτ k (by omega)]
    exact (stageRecord_toggleOn (lapIter (i + k) Parity.blank) (returnMask i j)
      (visitedIter (i + k) Parity.blank emptyVisited) (zero_below i j τ hi hj h hτ k (by omega))
      (mask_zero_lap i j τ hi hj h hτ k (by omega)) hPi).symm

/-- **The shifted-data criterion before the break.** For odd returns with equal data and the least single-pass offset
τ, and every offset `k` with `k + 2 ≤ τ` (odd `k` included, where the shifted returns are even), the complete data of
the shifted pair (i + k, j + k) are equal exactly when no cell of the mask lies on a companion attached by the lap at
`i + k + 1`. -/
theorem shifted_data_iff (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k + 2 ≤ τ →
      (BlankReturnDataEq (i + k) (j + k) ↔
        ∀ x, returnMask i j x → ¬ CompanionCell (lapIter (i + k + 1) Parity.blank) x) := by
  intro k hk
  exact (shifted_data_iff_record i j τ hi hj h hτ k (by omega)).trans (shifted_record_iff i j τ hi hj h hτ k hk)

/-- Helper: below the break a mask cell lies in `K2 Parity.blank (i + k)` exactly when it lies on a companion attached
by the lap at `i + k + 1`, for `k + 2 ≤ τ`: by `K2_iff`, the other two parts of `K2` are the origin-curve cells of the
laps at `i + k` and `i + k + 1`, where the mask has visit count zero. -/
theorem mask_K2_iff_companion (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k + 2 ≤ τ → ∀ x, returnMask i j x →
      (K2 Parity.blank (i + k) x ↔ CompanionCell (lapIter (i + k + 1) Parity.blank) x) := by
  intro k hk x hx
  have z1 : visitCount (lapIter (i + k + 1) Parity.blank) x = 0 := by
    rw [Nat.add_assoc]
    exact zero_below i j τ hi hj h hτ (k + 1) (by omega) x hx
  have g0 : ¬ GammaCell (lapIter (i + k) Parity.blank) x :=
    (not_gammaCell_iff (lapIter (i + k) Parity.blank) x).mpr (zero_below i j τ hi hj h hτ k (by omega) x hx)
  have g1 : ¬ GammaCell (lapIter (i + k + 1) Parity.blank) x :=
    (not_gammaCell_iff (lapIter (i + k + 1) Parity.blank) x).mpr z1
  rw [K2_iff Parity.blank (i + k) x]
  constructor
  · intro hK
    rcases hK with k0 | k1 | k2
    · exact absurd k0 g0
    · exact absurd k1 g1
    · exact k2
  · intro hc
    exact Or.inr (Or.inr hc)

/-- **The two avoidance conditions agree before the break.** For odd returns with equal data and the least
single-pass offset τ, and every offset `k` with `k + 2 ≤ τ`, the mask avoids `K2 Parity.blank (i + k)` exactly when
it avoids the companions attached by the lap at `i + k + 1`. -/
theorem mask_avoids_K2_iff (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k + 2 ≤ τ →
      ((∀ x, returnMask i j x → ¬ K2 Parity.blank (i + k) x) ↔
        ∀ x, returnMask i j x → ¬ CompanionCell (lapIter (i + k + 1) Parity.blank) x) := by
  intro k hk
  constructor
  · intro hK x hx hc
    exact hK x hx ((mask_K2_iff_companion i j τ hi hj h hτ k hk x hx).mpr hc)
  · intro hC x hx hK
    exact hC x hx ((mask_K2_iff_companion i j τ hi hj h hτ k hk x hx).mp hK)

/-- **The shifted-data criterion in the K2 form.** For odd returns with equal data and the least single-pass offset τ,
and every offset `k` with `k + 2 ≤ τ`, the complete data of the shifted pair (i + k, j + k) are equal exactly when the
mask avoids `K2 Parity.blank (i + k)`. -/
theorem shifted_data_iff_K2 (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k + 2 ≤ τ →
      (BlankReturnDataEq (i + k) (j + k) ↔ ∀ x, returnMask i j x → ¬ K2 Parity.blank (i + k) x) := by
  intro k hk
  exact (shifted_data_iff i j τ hi hj h hτ k hk).trans (mask_avoids_K2_iff i j τ hi hj h hτ k hk).symm

/-- **A mask cell on the indicated companion lies in the stored π domain.** For odd returns with equal data and the
least single-pass offset τ, and every offset `k` with `k + 2 ≤ τ`, a mask cell on a companion attached by the lap at
`i + k + 1` lies in the stored π domain of the record at `i + k`: it is off the origin curves of the laps at `i + k`
and `i + k + 1`, where the mask has visit count zero. -/
theorem mask_companion_in_piDom (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k + 2 ≤ τ → ∀ x, returnMask i j x → CompanionCell (lapIter (i + k + 1) Parity.blank) x →
      (stageRecord (lapIter (i + k) Parity.blank) (visitedIter (i + k) Parity.blank emptyVisited)).erase.PiDom x := by
  intro k hk x hx hc
  have hc' : CompanionCell (lapSymbols (lapIter (i + k) Parity.blank)) x := by
    rw [← lapIter_succ']
    exact hc
  exact stageRecord_piDom_of (lapIter (i + k) Parity.blank) (visitedIter (i + k) Parity.blank emptyVisited) x hc'
    ((not_gammaCell_iff (lapIter (i + k) Parity.blank) x).mpr (zero_below i j τ hi hj h hτ k (by omega) x hx))
    ((not_gammaCell_iff (lapSymbols (lapIter (i + k) Parity.blank)) x).mpr
      (mask_zero_lap i j τ hi hj h hτ k (by omega) x hx))

/-- **At the original pair the mask avoids K2.** For odd returns with equal data, no cell of the mask lies in
`K2 Parity.blank i`: the mask is off the origin curves of the laps at `i` and `i + 1` and off the companions attached
by the lap at `i + 1` (`returnMask_off_origin_curves`). -/
theorem original_mask_avoids_K2 (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :
    ∀ x, returnMask i j x → ¬ K2 Parity.blank i x := by
  intro x hx hK
  obtain ⟨g0, g1, _, nc⟩ := returnMask_off_origin_curves i j hi hj h x hx
  rcases (K2_iff Parity.blank i x).mp hK with k0 | k1 | k2
  · exact g0 k0
  · exact g1 k1
  · exact nc k2

#print axioms pi_ne_toggleOn
#print axioms mask_zero_lap
#print axioms shifted_pi_ne
#print axioms shifted_data_iff_record
#print axioms shifted_record_iff
#print axioms shifted_data_iff
#print axioms mask_K2_iff_companion
#print axioms mask_avoids_K2_iff
#print axioms shifted_data_iff_K2
#print axioms mask_companion_in_piDom
#print axioms original_mask_avoids_K2

end TurmiteLean.Highways.PlateauTerminalSliding
