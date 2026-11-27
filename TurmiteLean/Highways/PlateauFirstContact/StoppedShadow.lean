import TurmiteLean.Highways.PlateauFirstContact.Contact
import TurmiteLean.Parity.ContactParity

/-!
# The stopped shadow: the field relation up to the first single pass, and the break one lap later (new module)

New in the M2 plateau first-single-pass milestone of 2026-11-27; it changes no existing module, definition or theorem
statement. It imports `Contact` (and through it `LocalLaws` and the plateau-separation shadow module) and
`TurmiteLean.Parity.ContactParity` (for `stageCertificate_succ_τ`, the update of the actual labels); no plateau
geometry.

**Every theorem here is CONDITIONAL on a collision.** Each one assumes `i % 2 = 1`, `j % 2 = 1` and
`BlankReturnDataEq i j`, together with `FirstSinglePass i j τ` for the least single-pass offset τ chosen in `Contact`
(the last one assumes `i < j` instead and derives τ). Nothing here says that a collision exists. Given one, the first
contact of the mask is FORCED, not forbidden: it happens at the lap `i + τ`, and the shadow relation stops one lap
later.

**What is proved, with the exact offsets.** With M = `returnMask i j`, σ_r = `lapIter r Parity.blank`,
V_r = `visitedIter r Parity.blank emptyVisited`, h_r = `historyParity Parity.blank blank_blockAligned r` and
δ = `labelDifference i j`:
* `zero_below`: for every k < τ every cell of M has visit count 0 in σ_{i+k};
* `field_shadow_upto`: σ_{j+k} = `toggleOn` σ_{i+k} M for every k ≤ τ;
* `visitCount_shadow_upto`: σ_{j+k} and σ_{i+k} have the same visit counts for every k ≤ τ;
* `visited_shadow_upto`: V_{j+k} = V_{i+k} for every k ≤ τ + 1;
* `mask_not_double_at` and `mask_positive_iff_singlePass`: at the offset τ no mask cell has count 2, so the mask cells
  of positive count are exactly the singly passed ones: τ is also the first geometric contact;
* `rotor_break`: the rotors of σ_{j+τ+1} and σ_{i+τ+1} differ exactly at the mask cells singly passed by the lap
  i + τ (the second local law applied to that lap), a nonempty set;
* `no_toggle_after`: hence σ_{j+τ+1} is the toggle of σ_{i+τ+1} on NO cell predicate whatever;
* `label_shadow_upto`: h_{j+k} p = h_{i+k} p + δ p at every half-edge p, for every k ≤ τ + 1;
* `labelDifference_shift`: equivalently `labelDifference (i + k) (j + k) = labelDifference i j` for every k ≤ τ + 1;
* `first_single_pass_shadow`: the statement of §8 of `docs/m2_plateau_first_contact_report.md`, assembled from the
  clauses above for the least τ.

No field relation at τ + 1 is stated, and nothing is claimed beyond τ + 1. The rotor difference at τ + 1 concerns the
SHIFTED pair of returns i + τ + 1 and j + τ + 1; it contradicts nothing about the original pair i, j, whose data are
equal by hypothesis. The label identity uses only the actual labels and addition in `Parity`; later admissibility of
δ would need a separate argument and is not claimed.

**How.** The field relation by induction from `field_eq_toggle`: at an offset k < τ the relation at k and the two H1
proofs (`stageH1` at i + k and, through the relation, at j + k) exclude count 2 on M (`no_double_pass_of_H1`), the
minimality of τ excludes count 1, and `field_shadow_step` gives the relation at k + 1. The visited sets through
`visitCount_toggleOn` and `visited_shadow_step`, one offset further than the fields. The labels through
`stageCertificate_eq_history`, `stageCertificate_succ_τ` and `lapLabels`: while the fields are related the tilings
agree, so the origin curves agree and both label updates add the same `gammaParity` at every half-edge
(`gammaParity_toggleOn`); the update at τ gives the identity at τ + 1 although the rotors then differ.

**Inherited, not reproved.** `field_eq_toggle`, `field_shadow_step`, `visited_shadow_step` and the definitions
`labelDifference`, `returnMask` (plateau-separation shadow module); `stageH1`, `stageCertificate`,
`stageCertificate_eq_history`, `stageCertificate_succ_τ`, `blankReturnDataEq_iff`, `visitCount_toggleOn`,
`rotorOf_toggleOn`, `visitCount_cases`, `lapIter_succ'` and the definitions `lapLabels`, `gammaParity` and
`historyParity`; from the sibling modules `no_double_pass_of_H1`, `rotorOf_lapSymbols_toggleOn_ne_iff`,
`gammaParity_toggleOn`, `parity_add_add_self_cancel`, `parity_add_add_swap`, `firstSinglePass_exists` and
`firstSinglePass_three_le`.

**Still open, and deferred.** Whether any collision exists, and determination on R. Deferred: the classification of
the data of shifted pairs (their equality or inequality), persistence of the components of the support of δ,
one-sided attachment, mirror symmetry of the contact, the terminal normal form, terminal sliding and later
admissibility of δ. Offsets are added to the variable indices `i` and `j` only; no stage is evaluated at a concrete
index.
-/

namespace TurmiteLean.Highways.PlateauFirstContact
open TurmiteLean.Parity PlateauSeparation

/-- **The field relation up to τ.** For odd returns with equal data and the least single-pass offset τ, the stage field
at `j + k` is the stage field at `i + k` toggled on the mask, for every `k ≤ τ`. At each offset `k < τ` the relation
at `k` and the two H1 proofs (`stageH1` at `i + k` and, through the relation, at `j + k`) exclude a double pass on the
mask, the minimality of τ excludes a single pass, and `field_shadow_step` gives the relation at `k + 1`. -/
theorem field_shadow_upto (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k ≤ τ → lapIter (j + k) Parity.blank = toggleOn (lapIter (i + k) Parity.blank) (returnMask i j) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact field_eq_toggle i j hi hj h
  | succ k ih =>
    intro hk
    have hlt : k < τ := Nat.lt_of_succ_le hk
    have hI := ih (Nat.le_of_lt hlt)
    have h1 : H1 (lapIter (i + k) Parity.blank) := stageH1 Parity.blank blank_blockAligned (i + k)
    have h2 : H1 (toggleOn (lapIter (i + k) Parity.blank) (returnMask i j)) := by
      rw [← hI]
      exact stageH1 Parity.blank blank_blockAligned (j + k)
    have hz : ∀ x, returnMask i j x → visitCount (lapIter (i + k) Parity.blank) x = 0 := by
      intro x hx
      rcases visitCount_cases (lapIter (i + k) Parity.blank) x with c | c | c
      · exact c
      · exact (hτ.2 k hlt x ⟨hx, c⟩).elim
      · exact absurd c (no_double_pass_of_H1 _ _ h1 h2 x hx)
    exact field_shadow_step i j k hz hI

/-- **No mask cell is touched below τ.** For odd returns with equal data and the least single-pass offset τ, every
cell of the mask has visit count 0 in the stage field at `i + k`, for every `k < τ`: the field relation at `k` and the
two H1 proofs exclude count 2, the minimality of τ excludes count 1. -/
theorem zero_below (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k < τ → ∀ x, returnMask i j x → visitCount (lapIter (i + k) Parity.blank) x = 0 := by
  intro k hk x hx
  have hI := field_shadow_upto i j τ hi hj h hτ k (Nat.le_of_lt hk)
  have h1 : H1 (lapIter (i + k) Parity.blank) := stageH1 Parity.blank blank_blockAligned (i + k)
  have h2 : H1 (toggleOn (lapIter (i + k) Parity.blank) (returnMask i j)) := by
    rw [← hI]
    exact stageH1 Parity.blank blank_blockAligned (j + k)
  rcases visitCount_cases (lapIter (i + k) Parity.blank) x with c | c | c
  · exact c
  · exact (hτ.2 k hk x ⟨hx, c⟩).elim
  · exact absurd c (no_double_pass_of_H1 _ _ h1 h2 x hx)

/-- **Equal visit counts up to τ.** For odd returns with equal data and the least single-pass offset τ, the stage fields
at `j + k` and `i + k` have the same visit counts, for every `k ≤ τ` (a toggle keeps every visit count). -/
theorem visitCount_shadow_upto (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k ≤ τ → visitCount (lapIter (j + k) Parity.blank) = visitCount (lapIter (i + k) Parity.blank) := by
  intro k hk
  rw [field_shadow_upto i j τ hi hj h hτ k hk]
  exact visitCount_toggleOn _ _

/-- **Equal visited sets up to τ + 1.** For odd returns with equal data and the least single-pass offset τ, the stored
visited sets at `j + k` and `i + k` agree, for every `k ≤ τ + 1`: one offset beyond the field relation, because the
visited set after a lap reads the field only through its visit counts. -/
theorem visited_shadow_upto (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k ≤ τ + 1 →
      visitedIter (j + k) Parity.blank emptyVisited = visitedIter (i + k) Parity.blank emptyVisited := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ((blankReturnDataEq_iff i j).mp h).1.symm
  | succ k ih =>
    intro hk
    have hle : k ≤ τ := Nat.le_of_succ_le_succ hk
    exact visited_shadow_step i j k (visitCount_shadow_upto i j τ hi hj h hτ k hle) (ih (Nat.le_succ_of_le hle))

/-- **No double pass on the mask at τ.** For odd returns with equal data and the least single-pass offset τ, no cell of
the mask has visit count 2 in the stage field at `i + τ`. -/
theorem mask_not_double_at (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ x, returnMask i j x → visitCount (lapIter (i + τ) Parity.blank) x ≠ 2 := by
  have hI := field_shadow_upto i j τ hi hj h hτ τ (Nat.le_refl τ)
  have h1 : H1 (lapIter (i + τ) Parity.blank) := stageH1 Parity.blank blank_blockAligned (i + τ)
  have h2 : H1 (toggleOn (lapIter (i + τ) Parity.blank) (returnMask i j)) := by
    rw [← hI]
    exact stageH1 Parity.blank blank_blockAligned (j + τ)
  exact no_double_pass_of_H1 _ _ h1 h2

/-- **The first geometric contact is the first single-pass contact.** For odd returns with equal data and the least
single-pass offset τ, a mask cell has positive visit count at `i + τ` exactly when it is singly passed there. -/
theorem mask_positive_iff_singlePass (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ x, (returnMask i j x ∧ 0 < visitCount (lapIter (i + τ) Parity.blank) x) ↔ SinglePass i j τ x := by
  intro x
  constructor
  · intro hpos
    obtain ⟨hx, p⟩ := hpos
    refine ⟨hx, ?_⟩
    rcases visitCount_cases (lapIter (i + τ) Parity.blank) x with c | c | c
    · rw [c] at p
      exact absurd p (Nat.lt_irrefl 0)
    · exact c
    · exact absurd c (mask_not_double_at i j τ hi hj h hτ x hx)
  · intro hs
    obtain ⟨hx, c⟩ := hs
    refine ⟨hx, ?_⟩
    rw [c]
    exact Nat.zero_lt_one

/-- **The rotor break at τ + 1.** For odd returns with equal data and the least single-pass offset τ, the rotors of the
stage fields at `j + (τ + 1)` and `i + (τ + 1)` differ at a cell exactly when it is a mask cell singly passed by the lap
at `i + τ`: the second local law applied to that lap. The difference concerns the shifted pair of returns, not the
original pair. -/
theorem rotor_break (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ x, rotorOf (lapIter (j + (τ + 1)) Parity.blank x) ≠ rotorOf (lapIter (i + (τ + 1)) Parity.blank x) ↔
      SinglePass i j τ x := by
  intro x
  have ej : j + (τ + 1) = (j + τ) + 1 := (Nat.add_assoc j τ 1).symm
  have ei : i + (τ + 1) = (i + τ) + 1 := (Nat.add_assoc i τ 1).symm
  rw [ej, ei, lapIter_succ', lapIter_succ', field_shadow_upto i j τ hi hj h hτ τ (Nat.le_refl τ)]
  exact rotorOf_lapSymbols_toggleOn_ne_iff (lapIter (i + τ) Parity.blank) (returnMask i j) x

/-- **No toggle relation of any form at τ + 1.** For odd returns with equal data and the least single-pass offset τ,
the stage field at `j + (τ + 1)` is the toggle of the stage field at `i + (τ + 1)` on no cell predicate at all: a toggle
keeps every rotor, while the rotors differ at a singly passed mask cell (`rotor_break`). -/
theorem no_toggle_after (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ¬ ∃ T : Cell → Prop,
      lapIter (j + (τ + 1)) Parity.blank = toggleOn (lapIter (i + (τ + 1)) Parity.blank) T := by
  intro hex
  obtain ⟨T, hT⟩ := hex
  obtain ⟨x, hx⟩ := hτ.1
  apply (rotor_break i j τ hi hj h hτ x).mpr hx
  rw [hT]
  exact rotorOf_toggleOn _ _ _

/-- **The label identity up to τ + 1.** For odd returns with equal data and the least single-pass offset τ, the actual
label at `j + k` is the actual label at `i + k` plus the label difference δ = `labelDifference i j`, at every
half-edge, for every `k ≤ τ + 1`. The actual label update (`stageCertificate_eq_history`, `stageCertificate_succ_τ`
and `lapLabels`) adds the origin-curve indicator of the field being lapped, which is the same for the two related
fields (`gammaParity_toggleOn`). -/
theorem label_shadow_upto (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k ≤ τ + 1 → ∀ p : LatticeHalfEdge,
      historyParity Parity.blank blank_blockAligned (j + k) p =
        historyParity Parity.blank blank_blockAligned (i + k) p + labelDifference i j p := by
  have upd : ∀ (m : Nat) (p : LatticeHalfEdge), historyParity Parity.blank blank_blockAligned (m + 1) p =
      historyParity Parity.blank blank_blockAligned m p + gammaParity (lapIter m Parity.blank) p := by
    intro m p
    have h1 : (stageCertificate Parity.blank blank_blockAligned (m + 1)).τ p =
        historyParity Parity.blank blank_blockAligned (m + 1) p :=
      stageCertificate_eq_history Parity.blank blank_blockAligned (m + 1) p
    have h0 : (stageCertificate Parity.blank blank_blockAligned m).τ p =
        historyParity Parity.blank blank_blockAligned m p :=
      stageCertificate_eq_history Parity.blank blank_blockAligned m p
    rw [← h1, ← h0]
    exact stageCertificate_succ_τ Parity.blank blank_blockAligned m p
  intro k
  induction k with
  | zero =>
    intro _ p
    show historyParity Parity.blank blank_blockAligned j p =
      historyParity Parity.blank blank_blockAligned i p +
        (historyParity Parity.blank blank_blockAligned i p + historyParity Parity.blank blank_blockAligned j p)
    exact (parity_add_add_self_cancel _ _).symm
  | succ k ih =>
    intro hk p
    have hle : k ≤ τ := Nat.le_of_succ_le_succ hk
    have g : gammaParity (lapIter (j + k) Parity.blank) p = gammaParity (lapIter (i + k) Parity.blank) p := by
      rw [field_shadow_upto i j τ hi hj h hτ k hle, gammaParity_toggleOn]
    have ej : j + (k + 1) = (j + k) + 1 := (Nat.add_assoc j k 1).symm
    have ei : i + (k + 1) = (i + k) + 1 := (Nat.add_assoc i k 1).symm
    rw [ej, ei, upd (j + k) p, upd (i + k) p, ih (Nat.le_succ_of_le hle) p, g]
    exact parity_add_add_swap _ _ _

/-- **The label difference is unchanged up to τ + 1.** For odd returns with equal data and the least single-pass
offset τ, `labelDifference (i + k) (j + k) = labelDifference i j` for every `k ≤ τ + 1` (the label identity,
rearranged in `Parity`). -/
theorem labelDifference_shift (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k ≤ τ + 1 → labelDifference (i + k) (j + k) = labelDifference i j := by
  intro k hk
  funext p
  show historyParity Parity.blank blank_blockAligned (i + k) p +
      historyParity Parity.blank blank_blockAligned (j + k) p = labelDifference i j p
  rw [label_shadow_upto i j τ hi hj h hτ k hk p]
  exact parity_add_add_self_cancel _ _

/-- **The first single-pass shadow** (the statement of §8 of the first-contact report). For odd returns `i < j` with
equal data there is an offset τ — the least single-pass offset — with `3 ≤ τ` and `i + τ < j`, no mask cell touched
below τ, a singly passed mask cell at τ, the field relation for every `k ≤ τ`, equal visited sets for every
`k ≤ τ + 1`, and rotors at `τ + 1` differing exactly at the mask cells singly passed at τ. -/
theorem first_single_pass_shadow (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (h : BlankReturnDataEq i j) :
    ∃ τ : Nat, 3 ≤ τ ∧ i + τ < j ∧
      (∀ k, k < τ → ∀ x, returnMask i j x → visitCount (lapIter (i + k) Parity.blank) x = 0) ∧
      (∃ x, returnMask i j x ∧ visitCount (lapIter (i + τ) Parity.blank) x = 1) ∧
      (∀ k, k ≤ τ → lapIter (j + k) Parity.blank = toggleOn (lapIter (i + k) Parity.blank) (returnMask i j)) ∧
      (∀ k, k ≤ τ + 1 → visitedIter (j + k) Parity.blank emptyVisited =
        visitedIter (i + k) Parity.blank emptyVisited) ∧
      (∀ x, rotorOf (lapIter (j + (τ + 1)) Parity.blank x) ≠ rotorOf (lapIter (i + (τ + 1)) Parity.blank x) ↔
        returnMask i j x ∧ visitCount (lapIter (i + τ) Parity.blank) x = 1) := by
  obtain ⟨τ, hτ, hlt⟩ := firstSinglePass_exists i j hi hj hij h
  exact ⟨τ, firstSinglePass_three_le i j τ hi hj h hτ, hlt, zero_below i j τ hi hj h hτ, hτ.1,
    field_shadow_upto i j τ hi hj h hτ, visited_shadow_upto i j τ hi hj h hτ, rotor_break i j τ hi hj h hτ⟩

#print axioms zero_below
#print axioms field_shadow_upto
#print axioms visitCount_shadow_upto
#print axioms visited_shadow_upto
#print axioms mask_not_double_at
#print axioms mask_positive_iff_singlePass
#print axioms rotor_break
#print axioms no_toggle_after
#print axioms label_shadow_upto
#print axioms labelDifference_shift
#print axioms first_single_pass_shadow

end TurmiteLean.Highways.PlateauFirstContact
