import TurmiteLean.Highways.PlateauTerminalSliding.Witnesses

/-!
# The exact two-step slide (new module)

New in the M2 plateau terminal-sliding milestone of 2026-11-27; it changes no existing module, definition or theorem
statement. It imports `Witnesses` (and through it `ShiftedData` and the stopped shadow of the first-single-pass
milestone); no plateau geometry and no contact bound.

**Setting.** As in `ShiftedData`: σ_r = `lapIter r Parity.blank`, M = `returnMask i j`, δ = `labelDifference i j`,
and τ the least single-pass offset of the odd returns `i` and `j` with equal data (`FirstSinglePass i j τ`, so
3 ≤ τ by `firstSinglePass_three_le`). The slid pair is (i + 2, j + 2).

**What is proved.**
* `two_step_slide_iff`, the exact two-step slide: the complete data at (i + 2, j + 2) are equal exactly when 4 ≤ τ
  and no cell of M lies on a companion attached by the lap at i + 3. For τ = 3 both sides fail: the left by the F1
  witness at k = 2 = τ − 1 (`shifted_data_ne_at_tau_minus_one`), the right by its first clause. For τ ≥ 4 it is the
  criterion of `ShiftedData` at k = 2 (`shifted_data_iff`).
* `slide_requires_five`: a successful slide requires τ ≥ 5. At τ = 4 the offset 2 is the endpoint τ − 2 of the four
  guaranteed differences (`shifted_data_ne_at_tau_minus_two`).
* `returnMask_shift`, for every k ≤ τ + 1: the return mask of the shifted pair (i + k, j + k) is M, from
  `labelDifference_shift` and the definition of `returnMask`.
* `firstSinglePass_shift`, for every k ≤ τ: the least single-pass offset of the shifted pair (i + k, j + k) is
  τ − k. The contact witness and its minimality are transported by reindexing `SinglePass`: the lap at offset m of
  the shifted pair is the lap at offset k + m of the original pair, with the same mask.
* `firstSinglePass_shift_two`: in particular `FirstSinglePass (i + 2) (j + 2) (τ - 2)`.
* `slide_package`: for a successful slide, (i + 2, j + 2) is an ordered odd collision with label difference δ,
  return mask M and least single-pass offset τ − 2, and 5 ≤ τ. These facts justify applying the criterion again to
  the new pair.

**Every theorem here is CONDITIONAL on a collision**: each one assumes `i % 2 = 1`, `j % 2 = 1`,
`BlankReturnDataEq i j` and `FirstSinglePass i j τ`; `slide_package` also assumes `i < j`, and it alone uses an order
between `i` and `j`. There are no helpers in this module.

**Inherited, not reproved.** `firstSinglePass_three_le` and `labelDifference_shift` (the first-single-pass milestone);
the definitions `SinglePass`, `FirstSinglePass`, `returnMask` and `changeMask`; from the sibling modules
`shifted_data_iff`, `shifted_data_ne_at_tau_minus_two` and `shifted_data_ne_at_tau_minus_one`.

**Still open, and outside this milestone.** Whether any collision exists, and determination on R, stay open;
nothing here says that a collision exists or that none exists. The slide concerns the immediate successor
(i + 2, j + 2) only. Not stated, not used and not claimed: persistence of components at τ + 1, persistence of
unrelated components, admissibility of the label difference at a shifted stage from mask equality alone (at a
successful slide the new pair is itself a collision, and its own hypotheses are what any later argument uses),
reflection, a general component classification and a reachability proof. No proof here uses component persistence
(a comparison of the curve connectivity of the tilings at two different offsets). Offsets are added to the variable
indices `i` and `j` only; no stage is evaluated at a concrete index.
-/

namespace TurmiteLean.Highways.PlateauTerminalSliding
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- **The exact two-step slide.** For odd returns with equal data and the least single-pass offset τ, the complete data
of the pair (i + 2, j + 2) are equal exactly when `4 ≤ τ` and no cell of the mask lies on a companion attached by the
lap at `i + 3`. At τ = 3 the F1 witness at offset 2 = τ − 1 excludes equality; for τ ≥ 4 this is the shifted-data
criterion at offset 2. -/
theorem two_step_slide_iff (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    (BlankReturnDataEq (i + 2) (j + 2) ↔
      4 ≤ τ ∧ ∀ x, returnMask i j x → ¬ CompanionCell (lapIter (i + 3) Parity.blank) x) := by
  have t3 := firstSinglePass_three_le i j τ hi hj h hτ
  rcases Nat.lt_or_ge τ 4 with lt | ge
  · have w8 := shifted_data_ne_at_tau_minus_one i j τ hi hj h hτ
    rw [show τ - 1 = 2 by omega] at w8
    exact ⟨fun hd => absurd hd w8, fun hr => absurd hr.1 (by omega)⟩
  · have p3 := shifted_data_iff i j τ hi hj h hτ 2 (by omega)
    rw [show i + 2 + 1 = i + 3 by omega] at p3
    exact ⟨fun hd => ⟨ge, p3.mp hd⟩, fun hr => p3.mpr hr.2⟩

/-- **A successful slide requires τ ≥ 5.** For odd returns with equal data and the least single-pass offset τ, equal
complete data at (i + 2, j + 2) force `5 ≤ τ`: the slide criterion gives `4 ≤ τ`, and at τ = 4 the offset 2 is the
endpoint τ − 2 of the guaranteed differences. -/
theorem slide_requires_five (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    BlankReturnDataEq (i + 2) (j + 2) → 5 ≤ τ := by
  intro hd
  have ge4 : 4 ≤ τ := ((two_step_slide_iff i j τ hi hj h hτ).mp hd).1
  rcases Nat.lt_or_ge τ 5 with lt | ge
  · have w7 := shifted_data_ne_at_tau_minus_two i j τ hi hj h hτ
    rw [show τ - 2 = 2 by omega] at w7
    exact absurd hd w7
  · exact ge

/-- **The mask is unchanged up to τ + 1.** For odd returns with equal data and the least single-pass offset τ, the
return mask of the shifted pair (i + k, j + k) is the original mask, for every `k ≤ τ + 1`: the label difference is
unchanged on this range (`labelDifference_shift`), and the mask is its `changeMask`. -/
theorem returnMask_shift (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k ≤ τ + 1 → returnMask (i + k) (j + k) = returnMask i j := by
  intro k hk
  show changeMask (labelDifference (i + k) (j + k)) = changeMask (labelDifference i j)
  rw [labelDifference_shift i j τ hi hj h hτ k hk]

/-- **The least single-pass offset slides with the pair.** For odd returns with equal data and the least single-pass
offset τ, the shifted pair (i + k, j + k) has least single-pass offset `τ - k`, for every `k ≤ τ`: the lap at offset
m of the shifted pair is the lap at offset `k + m` of the original pair, and the two pairs have the same mask, so the
contact witness and its minimality are transported by reindexing `SinglePass`. -/
theorem firstSinglePass_shift (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k ≤ τ → FirstSinglePass (i + k) (j + k) (τ - k) := by
  intro k hk
  have hM : returnMask (i + k) (j + k) = returnMask i j :=
    returnMask_shift i j τ hi hj h hτ k (Nat.le_succ_of_le hk)
  have reindex : ∀ m x, SinglePass (i + k) (j + k) m x ↔ SinglePass i j (k + m) x := by
    intro m x
    show (returnMask (i + k) (j + k) x ∧ visitCount (lapIter (i + k + m) Parity.blank) x = 1) ↔
      (returnMask i j x ∧ visitCount (lapIter (i + (k + m)) Parity.blank) x = 1)
    rw [hM, Nat.add_assoc]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hs⟩ := hτ.1
    refine ⟨x, (reindex (τ - k) x).mpr ?_⟩
    rw [show k + (τ - k) = τ by omega]
    exact hs
  · intro m hm x hs
    exact hτ.2 (k + m) (by omega) x ((reindex m x).mp hs)

/-- **The least single-pass offset of the slid pair.** For odd returns with equal data and the least single-pass offset
τ, the pair (i + 2, j + 2) has least single-pass offset `τ - 2`. -/
theorem firstSinglePass_shift_two (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    FirstSinglePass (i + 2) (j + 2) (τ - 2) := by
  have t3 := firstSinglePass_three_le i j τ hi hj h hτ
  exact firstSinglePass_shift i j τ hi hj h hτ 2 (by omega)

/-- **What a successful slide transports.** For odd returns `i < j` with equal data and the least single-pass offset
τ, if the complete data at (i + 2, j + 2) are equal, then `i + 2` and `j + 2` are odd, `i + 2 < j + 2`, their data are
equal, their label difference is the original δ, their return mask is the original M, their least single-pass offset
is `τ - 2`, and `5 ≤ τ`. -/
theorem slide_package (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    BlankReturnDataEq (i + 2) (j + 2) →
      (i + 2) % 2 = 1 ∧ (j + 2) % 2 = 1 ∧ i + 2 < j + 2 ∧ BlankReturnDataEq (i + 2) (j + 2) ∧
      labelDifference (i + 2) (j + 2) = labelDifference i j ∧
      returnMask (i + 2) (j + 2) = returnMask i j ∧
      FirstSinglePass (i + 2) (j + 2) (τ - 2) ∧ 5 ≤ τ := by
  intro hd
  have t3 := firstSinglePass_three_le i j τ hi hj h hτ
  exact ⟨by omega, by omega, by omega, hd, labelDifference_shift i j τ hi hj h hτ 2 (by omega),
    returnMask_shift i j τ hi hj h hτ 2 (by omega), firstSinglePass_shift_two i j τ hi hj h hτ,
    slide_requires_five i j τ hi hj h hτ hd⟩

#print axioms two_step_slide_iff
#print axioms slide_requires_five
#print axioms returnMask_shift
#print axioms firstSinglePass_shift
#print axioms firstSinglePass_shift_two
#print axioms slide_package

end TurmiteLean.Highways.PlateauTerminalSliding
