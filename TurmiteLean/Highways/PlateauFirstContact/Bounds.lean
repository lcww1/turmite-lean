import TurmiteLean.Highways.PlateauFirstContact.StoppedShadow
import TurmiteLean.Highways.PlateauSeparation.EndStrip

/-!
# Strengthened contact bounds for the first single pass (new module)

New in the M2 plateau first-single-pass milestone of 2026-11-27; it changes no existing module, definition or theorem
statement. It imports `StoppedShadow` and the plateau-separation end-strip module (which brings the plateau geometry
and `lastReturn_even`).

The nine principal theorems below (`labelDifference_zero_on_gamma` to `first_single_pass_contact`) are CONDITIONAL on
a collision: odd returns `i` and `j` with `BlankReturnDataEq i j` (and `i < j` where a proof uses it), with the least
single-pass offset τ of `Contact`. The four helpers (three parity tables and the summed label update
`historyParity_blank_const_off_gamma`) assume no collision. Write δ = `labelDifference i j` and b_m = `lastReturn m`.

**What is proved.**
* `labelDifference_zero_on_gamma`: for every k ≤ τ, δ vanishes at every half-edge of the origin curve of the stage
  field at i + k. The fields at i + k and j + k have one tiling, so one origin curve; `gamma_label` gives both actual
  certificates their origin label on it; the returns i + k and j + k have the same parity, hence equal origin labels
  (`originIter_eq`); and the label identity `label_shadow_upto` then leaves δ = 0 there.
* `gap_bound`: i + τ + 2 ≤ j. A half-edge p with δ p = 1 exists (the mask is not empty, and `changeMask`); by the
  previous item p receives no label increment in the laps i, …, i + τ, so j ≤ i + τ + 1 would make the actual labels
  of p at i and at j equal, against δ p = 1: the update of the label of p needs a later lap before j. No
  component-persistence theorem is used.
* `gap_bound_parity`: i + τ + 2 + τ % 2 ≤ j, since i and j are odd; `gap_six`: i + 6 ≤ j (with 3 ≤ τ).
* `margin_bound`: for a rank m ≥ 1 with `firstReturn m ≤ i` and `j ≤ lastReturn m`, j + τ + 1 ≤ b_m. With
  q = b_m + 1 − j, if q ≤ τ + 1 then i + q lies in the plateau, the visited sets at j + q and i + q agree
  (`visited_shadow_upto`), and the converse direction of `plateau_correspondence` puts j + q = b_m + 1 in the plateau,
  which is false. The positive rank is a hypothesis; the indices i + q and j + q are positive because i and j are odd.
* `margin_bound_parity`: j + τ + 1 + τ % 2 ≤ b_m (`lastReturn_even`, j odd); `margin_five`: j + 5 ≤ b_m (with 3 ≤ τ).
  The margin improves on five exactly when τ ≥ 5.
* `contact_bounds_exists`: a common rank m ≥ 1 and both plateau memberships, derived from `odd_collision_same_plateau`,
  with both parity bounds for the same τ.
* `first_single_pass_contact`: every clause of the stopped shadow and both bounds, for ONE least offset τ.

**Inherited, not reproved.** `odd_collision_same_plateau`, `plateau_correspondence` and the definitions
`firstReturn`, `lastReturn`, `footprint` (plateau geometry); `lastReturn_even` (end-strip module); `stageCertificate`,
`stageCertificate_eq_history`, `stageCertificate_succ_τ`, `Certificate.gamma_label`, `originIter_eq`, `natParity`,
`onGamma_toggleOn`, `gammaParity_of_not`, `parity_add_zero`, `parity_double`, the definitions `returnMask`,
`labelDifference`, `changeMask` and `lapLabels`; and from the sibling modules `returnMask_nonempty`,
`firstSinglePass_exists`, `firstSinglePass_three_le` and the clauses of `StoppedShadow`.

**Still open, and deferred.** These bounds hold for every collision with its own τ; they give no way to compute τ,
and no contradiction. Whether any collision exists, and determination on R, stay open. Deferred: the classification of
the data of shifted pairs, persistence of the components of the support of δ, one-sided attachment, mirror symmetry
of the contact, the terminal normal form, terminal sliding and later admissibility of δ. Offsets are added to the
variable indices `i` and `j` only; no return, tour or area is evaluated at a concrete index.
-/

namespace TurmiteLean.Highways.PlateauFirstContact
open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Plateau PlateauSeparation

/-- Helper (a parity table): of two different parities one is `1`. -/
theorem parity_eq_one_of_ne (a b : Parity) (h : a ≠ b) : a = 1 ∨ b = 1 := by
  revert a b; decide

/-- Helper (a parity table): adding `d` to `a` gives `a` back only for `d = 0`. -/
theorem parity_eq_zero_of_add_eq_self (a d : Parity) (h : a + d = a) : d = 0 := by
  revert a d; decide

/-- Helper (a parity table): `1 ≠ 0` in `Parity`. -/
theorem parity_one_ne_zero : (1 : Parity) ≠ 0 := by
  decide

/-- Helper (the summed label update): if the half-edge `p` lies on none of the origin curves of the stage fields at
`i + m` with `m < n`, the actual label of `p` is the same at `i + n` as at `i`. Each actual label update
(`stageCertificate_eq_history`, `stageCertificate_succ_τ` and `lapLabels`) adds the origin-curve indicator of the
field being lapped, which is zero at `p` for those laps. -/
theorem historyParity_blank_const_off_gamma (i n : Nat) (p : LatticeHalfEdge)
    (hoff : ∀ m, m < n → ¬ OnGamma (lapIter (i + m) Parity.blank) p) :
    historyParity Parity.blank blank_blockAligned (i + n) p = historyParity Parity.blank blank_blockAligned i p := by
  have upd : ∀ m : Nat, historyParity Parity.blank blank_blockAligned (m + 1) p =
      historyParity Parity.blank blank_blockAligned m p + gammaParity (lapIter m Parity.blank) p := by
    intro m
    have h1 : (stageCertificate Parity.blank blank_blockAligned (m + 1)).τ p =
        historyParity Parity.blank blank_blockAligned (m + 1) p :=
      stageCertificate_eq_history Parity.blank blank_blockAligned (m + 1) p
    have h0 : (stageCertificate Parity.blank blank_blockAligned m).τ p =
        historyParity Parity.blank blank_blockAligned m p :=
      stageCertificate_eq_history Parity.blank blank_blockAligned m p
    rw [← h1, ← h0]
    exact stageCertificate_succ_τ Parity.blank blank_blockAligned m p
  induction n with
  | zero => rw [Nat.add_zero]
  | succ n ih =>
    have e : i + (n + 1) = (i + n) + 1 := (Nat.add_assoc i n 1).symm
    rw [e, upd (i + n), gammaParity_of_not _ _ (hoff n (Nat.lt_succ_self n)), parity_add_zero]
    exact ih (fun m hm => hoff m (Nat.lt_succ_of_lt hm))

/-- **δ vanishes on the common origin curve up to τ.** For odd returns with equal data and the least single-pass
offset τ, the label difference is zero at every half-edge of the origin curve of the stage field at `i + k`, for every
`k ≤ τ`. -/
theorem labelDifference_zero_on_gamma (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, k ≤ τ → ∀ q : LatticeHalfEdge, OnGamma (lapIter (i + k) Parity.blank) q → labelDifference i j q = 0 := by
  intro k hk q hq
  have hq' : OnGamma (lapIter (j + k) Parity.blank) q := by
    rw [field_shadow_upto i j τ hi hj h hτ k hk, onGamma_toggleOn]
    exact hq
  have li : historyParity Parity.blank blank_blockAligned (i + k) q = originIter (i + k) 0 :=
    (stageCertificate_eq_history Parity.blank blank_blockAligned (i + k) q).symm.trans
      ((stageCertificate Parity.blank blank_blockAligned (i + k)).gamma_label hq)
  have lj : historyParity Parity.blank blank_blockAligned (j + k) q = originIter (j + k) 0 :=
    (stageCertificate_eq_history Parity.blank blank_blockAligned (j + k) q).symm.trans
      ((stageCertificate Parity.blank blank_blockAligned (j + k)).gamma_label hq')
  have np : natParity (i + k) = natParity (j + k) := Fin.ext (show (i + k) % 2 = (j + k) % 2 by omega)
  have o : originIter (i + k) 0 = originIter (j + k) 0 := by
    rw [originIter_eq, originIter_eq, np]
  have d := label_shadow_upto i j τ hi hj h hτ k (Nat.le_succ_of_le hk) q
  rw [lj, li, ← o] at d
  exact parity_eq_zero_of_add_eq_self _ _ d.symm

/-- **The gap bound.** For odd returns `i < j` with equal data and the least single-pass offset τ, `i + τ + 2 ≤ j`: a
half-edge where δ = 1 receives no label increment in the laps `i, …, i + τ`, while its actual labels at `i` and `j`
differ. -/
theorem gap_bound (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) : i + τ + 2 ≤ j := by
  obtain ⟨x, hx⟩ := returnMask_nonempty i j hi hj hij h
  have hne : labelDifference i j ⟨x, (entryPair (oddColour x)).1⟩ ≠
      labelDifference i j ⟨x, (entryPair (oddColour x)).2⟩ := hx
  obtain ⟨p, hp⟩ : ∃ p : LatticeHalfEdge, labelDifference i j p = 1 := by
    rcases parity_eq_one_of_ne _ _ hne with e | e
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  apply Nat.le_of_not_gt
  intro hlt
  have hoff : ∀ m, m < j - i → ¬ OnGamma (lapIter (i + m) Parity.blank) p := by
    intro m hm hg
    have z := labelDifference_zero_on_gamma i j τ hi hj h hτ m (by omega) p hg
    rw [hp] at z
    exact parity_one_ne_zero z
  have hc := historyParity_blank_const_off_gamma i (j - i) p hoff
  rw [Nat.add_sub_of_le (Nat.le_of_lt hij)] at hc
  have d : labelDifference i j p = 0 := by
    show historyParity Parity.blank blank_blockAligned i p + historyParity Parity.blank blank_blockAligned j p = 0
    rw [hc]
    exact parity_double _
  rw [hp] at d
  exact parity_one_ne_zero d

/-- **The gap bound, parity form.** For odd returns `i < j` with equal data and the least single-pass offset τ,
`i + τ + 2 + τ % 2 ≤ j` (`j - i` is even). -/
theorem gap_bound_parity (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) : i + τ + 2 + τ % 2 ≤ j := by
  have g := gap_bound i j τ hi hj hij h hτ
  omega

/-- **The gap of six.** Odd returns `i < j` with equal data satisfy `i + 6 ≤ j` (the parity gap bound with `3 ≤ τ`). -/
theorem gap_six (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j) (h : BlankReturnDataEq i j) :
    i + 6 ≤ j := by
  obtain ⟨τ, hτ, _⟩ := firstSinglePass_exists i j hi hj hij h
  have t := firstSinglePass_three_le i j τ hi hj h hτ
  have g := gap_bound_parity i j τ hi hj hij h hτ
  omega

/-- **The plateau margin.** For a rank `m ≥ 1`, odd returns `i < j` of its plateau with equal data and the least
single-pass offset τ, `j + τ + 1 ≤ lastReturn m`: otherwise, with `q = lastReturn m + 1 - j ≤ τ + 1`, the equal visited
sets at `i + q` and `j + q` and the converse plateau correspondence would put `j + q = lastReturn m + 1` in the
plateau. -/
theorem margin_bound (m i j τ : Nat) (pos : 0 < m) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (lo : firstReturn m ≤ i) (up : j ≤ lastReturn m) (h : BlankReturnDataEq i j) (hτ : FirstSinglePass i j τ) :
    j + τ + 1 ≤ lastReturn m := by
  apply Nat.le_of_not_gt
  intro hgt
  generalize hq : lastReturn m + 1 - j = q
  have qle : q ≤ τ + 1 := by omega
  have jq : j + q = lastReturn m + 1 := by omega
  have iq_lo : firstReturn m ≤ i + q := by omega
  have iq_up : i + q ≤ lastReturn m := by omega
  have ipos : 0 < i + q := by omega
  have jpos : 0 < j + q := by omega
  have sh := visited_shadow_upto i j τ hi hj h hτ q qle
  have presI := (plateau_correspondence m (i + q) pos ipos).2.2.mp ⟨iq_lo, iq_up⟩
  have presJ : ∀ x, visitedIter (j + q) Parity.blank emptyVisited x = true ↔ x ∈ footprint m := by
    intro x
    rw [sh]
    exact presI x
  obtain ⟨_, inside⟩ := (plateau_correspondence m (j + q) pos jpos).2.2.mpr presJ
  omega

/-- **The plateau margin, parity form.** Under the hypotheses of `margin_bound`, `j + τ + 1 + τ % 2 ≤ lastReturn m`
(`lastReturn m` is even and `j` odd). -/
theorem margin_bound_parity (m i j τ : Nat) (pos : 0 < m) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (lo : firstReturn m ≤ i) (up : j ≤ lastReturn m) (h : BlankReturnDataEq i j) (hτ : FirstSinglePass i j τ) :
    j + τ + 1 + τ % 2 ≤ lastReturn m := by
  have b := margin_bound m i j τ pos hi hj hij lo up h hτ
  have even := lastReturn_even m
  omega

/-- **The margin of five.** For a rank `m ≥ 1` and odd returns `i < j` of its plateau with equal data,
`j + 5 ≤ lastReturn m` (the parity margin with `3 ≤ τ`). -/
theorem margin_five (m i j : Nat) (pos : 0 < m) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (lo : firstReturn m ≤ i) (up : j ≤ lastReturn m) (h : BlankReturnDataEq i j) : j + 5 ≤ lastReturn m := by
  obtain ⟨τ, hτ, _⟩ := firstSinglePass_exists i j hi hj hij h
  have t := firstSinglePass_three_le i j τ hi hj h hτ
  have b := margin_bound_parity m i j τ pos hi hj hij lo up h hτ
  omega

/-- **Both bounds with the rank derived.** For odd returns `i < j` with equal data and the least single-pass offset τ,
some rank `m ≥ 1` has both returns in its plateau (`odd_collision_same_plateau`), and there
`i + τ + 2 + τ % 2 ≤ j` and `j + τ + 1 + τ % 2 ≤ lastReturn m`. -/
theorem contact_bounds_exists (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (h : BlankReturnDataEq i j) (hτ : FirstSinglePass i j τ) :
    ∃ m : Nat, 0 < m ∧ firstReturn m ≤ i ∧ i ≤ lastReturn m ∧ firstReturn m ≤ j ∧ j ≤ lastReturn m ∧
      i + τ + 2 + τ % 2 ≤ j ∧ j + τ + 1 + τ % 2 ≤ lastReturn m := by
  obtain ⟨m, mpos, _, _, _, _, li, ui, lj, uj, _⟩ :=
    odd_collision_same_plateau i j hi hj (Nat.ne_of_lt hij) h
  exact ⟨m, mpos, li, ui, lj, uj, gap_bound_parity i j τ hi hj hij h hτ,
    margin_bound_parity m i j τ mpos hi hj hij li uj h hτ⟩

/-- **The first single-pass contact, every clause for one τ.** For odd returns `i < j` with equal data there is ONE
offset τ, the least single-pass offset, carrying every clause of the stopped shadow (`3 ≤ τ`, `i + τ < j`, no mask cell
touched below τ, a singly passed mask cell at τ, the field relation and equal visit counts for `k ≤ τ`, equal visited
sets and the label identity for `k ≤ τ + 1`, the rotor break at `τ + 1`), the gap bound and, for a rank with both
returns in its plateau, the margin bound. -/
theorem first_single_pass_contact (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (h : BlankReturnDataEq i j) :
    ∃ τ : Nat, FirstSinglePass i j τ ∧ 3 ≤ τ ∧ i + τ < j ∧
      (∀ k, k < τ → ∀ x, returnMask i j x → visitCount (lapIter (i + k) Parity.blank) x = 0) ∧
      (∃ x, returnMask i j x ∧ visitCount (lapIter (i + τ) Parity.blank) x = 1) ∧
      (∀ k, k ≤ τ → lapIter (j + k) Parity.blank = toggleOn (lapIter (i + k) Parity.blank) (returnMask i j)) ∧
      (∀ k, k ≤ τ → visitCount (lapIter (j + k) Parity.blank) = visitCount (lapIter (i + k) Parity.blank)) ∧
      (∀ k, k ≤ τ + 1 → visitedIter (j + k) Parity.blank emptyVisited =
        visitedIter (i + k) Parity.blank emptyVisited) ∧
      (∀ k, k ≤ τ + 1 → ∀ p : LatticeHalfEdge,
        historyParity Parity.blank blank_blockAligned (j + k) p =
          historyParity Parity.blank blank_blockAligned (i + k) p + labelDifference i j p) ∧
      (∀ x, rotorOf (lapIter (j + (τ + 1)) Parity.blank x) ≠ rotorOf (lapIter (i + (τ + 1)) Parity.blank x) ↔
        returnMask i j x ∧ visitCount (lapIter (i + τ) Parity.blank) x = 1) ∧
      i + τ + 2 + τ % 2 ≤ j ∧
      ∃ m : Nat, 0 < m ∧ firstReturn m ≤ i ∧ i ≤ lastReturn m ∧ firstReturn m ≤ j ∧ j ≤ lastReturn m ∧
        j + τ + 1 + τ % 2 ≤ lastReturn m := by
  obtain ⟨τ, hτ, hlt⟩ := firstSinglePass_exists i j hi hj hij h
  obtain ⟨m, mpos, li, ui, lj, uj, hgap, hmargin⟩ := contact_bounds_exists i j τ hi hj hij h hτ
  exact ⟨τ, hτ, firstSinglePass_three_le i j τ hi hj h hτ, hlt, zero_below i j τ hi hj h hτ, hτ.1,
    field_shadow_upto i j τ hi hj h hτ, visitCount_shadow_upto i j τ hi hj h hτ,
    visited_shadow_upto i j τ hi hj h hτ, label_shadow_upto i j τ hi hj h hτ, rotor_break i j τ hi hj h hτ,
    hgap, m, mpos, li, ui, lj, uj, hmargin⟩

#print axioms parity_eq_one_of_ne
#print axioms parity_eq_zero_of_add_eq_self
#print axioms parity_one_ne_zero
#print axioms historyParity_blank_const_off_gamma
#print axioms labelDifference_zero_on_gamma
#print axioms gap_bound
#print axioms gap_bound_parity
#print axioms gap_six
#print axioms margin_bound
#print axioms margin_bound_parity
#print axioms margin_five
#print axioms contact_bounds_exists
#print axioms first_single_pass_contact

end TurmiteLean.Highways.PlateauFirstContact
