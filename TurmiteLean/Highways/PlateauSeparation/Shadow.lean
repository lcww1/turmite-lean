import TurmiteLean.Parity.ReflectionReturns
import TurmiteLean.Parity.ReturnDataBridge

/-!
# The finite shadow of equal blank-return data (new module)

New in the M2 plateau end-strip milestone of 2026-11-26; it is not one of the M5 sources, and it changes no existing
module, definition or theorem statement. It imports two Parity modules and no Highways module: the shadow is proved
apart from the plateau geometry.

**Definitions.** For return indices `i` and `j` of the blank start, `labelDifference i j` is the actual label
difference δ, the sum of the two actual history labels, written exactly as in `blank_returns_classification`, and
`returnMask i j` is its existing toggle mask M = `changeMask (labelDifference i j)`.

**What is proved.** For odd `i` and `j` with `BlankReturnDataEq i j` (no order between `i` and `j` is assumed; the
classification allows `i = j`) everything about the mask is derived from `blank_returns_classification`: δ is
admissible (its first conjunct); `lapIter j Parity.blank = toggleOn (lapIter i Parity.blank) M` (its second conjunct,
`changedField σ δ` being `toggleOn σ (changeMask δ)` by definition); M is off the origin-curve cells at `i` and `i + 1`
and avoids the companion cells of lap `i + 1` (`changeMask_visitCount_zero`, `changeMask_visitCount_lap_zero`,
`changeMask_not_companion`); and, by `gammaCell_lap_confined`, M is off the origin-curve cells at `i + 2`. From these:
* the field relation `lapIter (j + k) Parity.blank = toggleOn (lapIter (i + k) Parity.blank) M` for every `k ≤ 3`;
* equal visit counts of the fields at `j + k` and `i + k` for every `k ≤ 3`;
* the visited-set relation `visitedIter (j + k) Parity.blank emptyVisited = visitedIter (i + k) Parity.blank
  emptyVisited` for every `k ≤ 4`.

**Why the visited sets reach one offset further than the fields.** Each lap step of the field relation applies
`lapSymbols_toggleOn`, which needs the visit counts of the field being lapped to vanish on M. They vanish at the
offsets 0, 1 and 2, so the field relation reaches offset 3 and no further. The visited set at offset `k + 1` is
`lapVisited` of the field and of the visited set at offset `k` (`visitedIter_succ'`), and `lapVisited` reads the field
only through its visit counts, which `visitCount_toggleOn` shows to be unchanged by the toggle; so equal visit counts
at offset 3 give equal visited sets at offset 4. No field relation at offset 4 is stated, used or claimed.

**Inherited, not reproved.** `blank_returns_classification`, `blankReturnDataEq_iff`, `changeMask_visitCount_zero`,
`changeMask_visitCount_lap_zero`, `changeMask_not_companion`, `gammaCell_lap_confined`, `gammaCell_iff`,
`not_gammaCell_iff`, `lapSymbols_toggleOn`, `visitCount_toggleOn`, `lapIter_succ'`, `visitedIter_succ'`, and the
definitions `changedField`, `changeMask`, `lapVisited` and `Untouched`.

**Not assumed.** No shifted-record equality, no correctness of external answers, no persistence of components and no
disjointness from a further origin curve: the hypotheses are the two oddness facts and `BlankReturnDataEq i j`.

**Still open.** Whether two distinct odd returns with equal data exist, and determination on R: nothing here decides
either. The offsets are handled by case analysis at the variable indices `i` and `j`; no proof in this module
evaluates a lap, a visited set or a visit count at a concrete index.
-/

namespace TurmiteLean.Highways.PlateauSeparation
open TurmiteLean.Parity

/-- The actual label difference δ of the returns `i` and `j` of the blank start: the sum of their actual history
labels, written exactly as in `blank_returns_classification`. -/
noncomputable def labelDifference (i j : Nat) : Labels :=
  fun q => historyParity Parity.blank blank_blockAligned i q + historyParity Parity.blank blank_blockAligned j q

/-- The toggle mask M of the label difference: the existing `changeMask` of `labelDifference i j`. -/
def returnMask (i j : Nat) : Cell → Prop := changeMask (labelDifference i j)

/-- For odd returns with equal data, the label difference is an admissible change of the stage at `i`: the first
conjunct of the classification. -/
theorem labelDifference_admissible (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :
    AdmissibleChange (lapIter i Parity.blank) (visitedIter i Parity.blank emptyVisited) (labelDifference i j) := by
  obtain ⟨hV, hrot, hrec⟩ := (blankReturnDataEq_iff i j).mp h
  exact (blank_returns_classification i j hi hj hV hrot hrec).1

/-- For odd returns with equal data, the field at `j` is the field at `i` toggled on the mask: the second conjunct of
the classification, `changedField σ δ` being `toggleOn σ (changeMask δ)` by definition. -/
theorem field_eq_toggle (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :
    lapIter j Parity.blank = toggleOn (lapIter i Parity.blank) (returnMask i j) := by
  obtain ⟨hV, hrot, hrec⟩ := (blankReturnDataEq_iff i j).mp h
  exact (blank_returns_classification i j hi hj hV hrot hrec).2.1

/-- No cell of the mask lies on the origin curve at `i`: its visit count there is zero (`changeMask_visitCount_zero`,
from admissibility). -/
theorem returnMask_visitCount_zero (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :
    ∀ x : Cell, returnMask i j x → visitCount (lapIter i Parity.blank) x = 0 :=
  changeMask_visitCount_zero (labelDifference_admissible i j hi hj h)

/-- No cell of the mask lies on the origin curve at `i + 1` (`changeMask_visitCount_lap_zero`, with `lapIter_succ'`). -/
theorem returnMask_visitCount_one_zero (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :
    ∀ x : Cell, returnMask i j x → visitCount (lapIter (i + 1) Parity.blank) x = 0 := by
  intro x hx
  rw [lapIter_succ']
  exact changeMask_visitCount_lap_zero (labelDifference_admissible i j hi hj h) x hx

/-- No companion cell of lap `i + 1` lies in the mask (`changeMask_not_companion`, with `lapIter_succ'`). -/
theorem returnMask_not_companion (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :
    ∀ x : Cell, CompanionCell (lapIter (i + 1) Parity.blank) x → ¬ returnMask i j x := by
  intro x hc
  rw [lapIter_succ'] at hc
  exact changeMask_not_companion (labelDifference_admissible i j hi hj h) x hc

/-- No cell of the mask lies on the origin curve at `i + 2`: by `gammaCell_lap_confined` that curve lies on the origin
curve at `i + 1` and on the companions of lap `i + 1`, and the mask avoids both. -/
theorem returnMask_visitCount_two_zero (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :
    ∀ x : Cell, returnMask i j x → visitCount (lapIter (i + 2) Parity.blank) x = 0 := by
  intro x hx
  have one : visitCount (lapIter (i + 1) Parity.blank) x = 0 := returnMask_visitCount_one_zero i j hi hj h x hx
  have notGamma : ¬ GammaCell (lapIter (i + 2) Parity.blank) x := by
    intro hg
    have e : i + 2 = (i + 1) + 1 := by omega
    rw [e, lapIter_succ'] at hg
    rcases gammaCell_lap_confined (lapIter (i + 1) Parity.blank) x hg with hg1 | hc
    · rw [gammaCell_iff] at hg1
      omega
    · exact returnMask_not_companion i j hi hj h x hc hx
  exact (not_gammaCell_iff _ x).mp notGamma

/-- The four avoidances in the form of the origin-curve and companion predicates: a mask cell lies on none of the
origin curves at `i`, `i + 1` and `i + 2`, and on no companion of lap `i + 1`. -/
theorem returnMask_off_origin_curves (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :
    ∀ x : Cell, returnMask i j x →
      ¬ GammaCell (lapIter i Parity.blank) x ∧ ¬ GammaCell (lapIter (i + 1) Parity.blank) x ∧
      ¬ GammaCell (lapIter (i + 2) Parity.blank) x ∧ ¬ CompanionCell (lapIter (i + 1) Parity.blank) x := by
  intro x hx
  have z0 := returnMask_visitCount_zero i j hi hj h x hx
  have z1 := returnMask_visitCount_one_zero i j hi hj h x hx
  have z2 := returnMask_visitCount_two_zero i j hi hj h x hx
  refine ⟨?_, ?_, ?_, fun hc => returnMask_not_companion i j hi hj h x hc hx⟩
  · rw [gammaCell_iff]
    omega
  · rw [gammaCell_iff]
    omega
  · rw [gammaCell_iff]
    omega

/-- Helper: one lap of the field relation. If the mask is off the origin curve of the field at `i + k` and the field
at `j + k` is the field at `i + k` toggled on the mask, the same holds one lap later (`lapIter_succ'`,
`lapSymbols_toggleOn`). -/
theorem field_shadow_step (i j k : Nat)
    (hz : ∀ x : Cell, returnMask i j x → visitCount (lapIter (i + k) Parity.blank) x = 0)
    (hk : lapIter (j + k) Parity.blank = toggleOn (lapIter (i + k) Parity.blank) (returnMask i j)) :
    lapIter (j + (k + 1)) Parity.blank = toggleOn (lapIter (i + (k + 1)) Parity.blank) (returnMask i j) := by
  have ej : j + (k + 1) = (j + k) + 1 := by omega
  have ei : i + (k + 1) = (i + k) + 1 := by omega
  rw [ej, ei, lapIter_succ', lapIter_succ', hk]
  exact lapSymbols_toggleOn _ _ hz

/-- The field relation at every offset `k ≤ 3`: the field at `j + k` is the field at `i + k` toggled on the mask. No
relation at offset 4 is claimed. -/
theorem field_shadow (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :
    ∀ k : Nat, k ≤ 3 →
      lapIter (j + k) Parity.blank = toggleOn (lapIter (i + k) Parity.blank) (returnMask i j) := by
  have f0 : lapIter (j + 0) Parity.blank = toggleOn (lapIter (i + 0) Parity.blank) (returnMask i j) :=
    field_eq_toggle i j hi hj h
  have f1 : lapIter (j + 1) Parity.blank = toggleOn (lapIter (i + 1) Parity.blank) (returnMask i j) :=
    field_shadow_step i j 0 (returnMask_visitCount_zero i j hi hj h) f0
  have f2 : lapIter (j + 2) Parity.blank = toggleOn (lapIter (i + 2) Parity.blank) (returnMask i j) :=
    field_shadow_step i j 1 (returnMask_visitCount_one_zero i j hi hj h) f1
  have f3 : lapIter (j + 3) Parity.blank = toggleOn (lapIter (i + 3) Parity.blank) (returnMask i j) :=
    field_shadow_step i j 2 (returnMask_visitCount_two_zero i j hi hj h) f2
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · exact f0
  · exact f1
  · exact f2
  · exact f3

/-- Equal visit counts of the fields at `j + k` and `i + k` for every offset `k ≤ 3` (the field relation and
`visitCount_toggleOn`). -/
theorem visitCount_shadow (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :
    ∀ k : Nat, k ≤ 3 →
      visitCount (lapIter (j + k) Parity.blank) = visitCount (lapIter (i + k) Parity.blank) := by
  intro k hk
  rw [field_shadow i j hi hj h k hk]
  exact visitCount_toggleOn _ _

/-- Helper: one lap of the visited-set relation. If the visit counts of the fields at `j + k` and `i + k` agree and so
do the visited sets, the visited sets agree one lap later (`visitedIter_succ'` and the definition of `lapVisited`). -/
theorem visited_shadow_step (i j k : Nat)
    (hc : visitCount (lapIter (j + k) Parity.blank) = visitCount (lapIter (i + k) Parity.blank))
    (hv : visitedIter (j + k) Parity.blank emptyVisited = visitedIter (i + k) Parity.blank emptyVisited) :
    visitedIter (j + (k + 1)) Parity.blank emptyVisited = visitedIter (i + (k + 1)) Parity.blank emptyVisited := by
  have ej : j + (k + 1) = (j + k) + 1 := by omega
  have ei : i + (k + 1) = (i + k) + 1 := by omega
  rw [ej, ei, visitedIter_succ', visitedIter_succ', hv]
  unfold lapVisited
  rw [hc]

/-- The visited-set relation at every offset `k ≤ 4`: the visited sets at `j + k` and `i + k` agree. It reaches one
offset beyond the field relation because the visited set at offset `k + 1` depends on the field at offset `k` only
through its visit counts. -/
theorem visited_shadow (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :
    ∀ k : Nat, k ≤ 4 →
      visitedIter (j + k) Parity.blank emptyVisited = visitedIter (i + k) Parity.blank emptyVisited := by
  have c := visitCount_shadow i j hi hj h
  have v0 : visitedIter (j + 0) Parity.blank emptyVisited = visitedIter (i + 0) Parity.blank emptyVisited :=
    ((blankReturnDataEq_iff i j).mp h).1.symm
  have v1 : visitedIter (j + 1) Parity.blank emptyVisited = visitedIter (i + 1) Parity.blank emptyVisited :=
    visited_shadow_step i j 0 (c 0 (by omega)) v0
  have v2 : visitedIter (j + 2) Parity.blank emptyVisited = visitedIter (i + 2) Parity.blank emptyVisited :=
    visited_shadow_step i j 1 (c 1 (by omega)) v1
  have v3 : visitedIter (j + 3) Parity.blank emptyVisited = visitedIter (i + 3) Parity.blank emptyVisited :=
    visited_shadow_step i j 2 (c 2 (by omega)) v2
  have v4 : visitedIter (j + 4) Parity.blank emptyVisited = visitedIter (i + 4) Parity.blank emptyVisited :=
    visited_shadow_step i j 3 (c 3 (by omega)) v3
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · exact v4

#print axioms labelDifference
#print axioms returnMask
#print axioms labelDifference_admissible
#print axioms field_eq_toggle
#print axioms returnMask_visitCount_zero
#print axioms returnMask_visitCount_one_zero
#print axioms returnMask_not_companion
#print axioms returnMask_visitCount_two_zero
#print axioms returnMask_off_origin_curves
#print axioms field_shadow_step
#print axioms field_shadow
#print axioms visitCount_shadow
#print axioms visited_shadow_step
#print axioms visited_shadow

end TurmiteLean.Highways.PlateauSeparation
