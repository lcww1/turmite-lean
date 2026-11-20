import TurmiteLean.Parity.SymmetricPair
import TurmiteLean.Parity.ChangeParityCount
import TurmiteLean.Parity.CornerCells

/-!
# The paired change and the zero-forcing constraint families, for an arbitrary field

The symbolic bridge of the zero-forcing milestone. Everything is stated for an ARBITRARY symbol field `σ`, visited set
`V`, origin label `o`, half-edge `p` or label change `ε`. K is the component of p in `tiling σ`, ςK the component of the
raw reflection `reflectHalfEdge p` (never `reflectEntry`), and `pairChange σ p` the reviewed paired change. Each lemma
states exactly the hypotheses it uses, drawn from `ReflInvariant σ`, `VisitedReflInvariant V`, a `Certificate σ V o`,
the distinctness of K and ςK, and three clauses of the reviewed `AllOddCornerFreeResidual σ V p`: every half-edge of K
is `AboveLine`, every cell of K is odd, no cell of K is an `IsCornerCell` of V.

* **Labels of a change.** `entry_sides_of_changeMask`: at a toggled cell exactly one entry side carries 1 (a closed
  `Parity` table). `changeMask_iff_exists_side_eq_one`: for a change constant on the tile arcs and without a
  cancelling both-arcs cell, the toggle mask is the set of cells with some side at 1. `changeMask_odd_of_support_odd`
  and `labels_ne_zero_of_eq_one`.
* **The support of the pair.** `connected_or_of_pairChange_eq_one` (no hypothesis), `pairChange_eq_one_iff` (under
  distinctness the paired change is 1 exactly on K ∪ ςK), `pairChange_entry_sides_off` (0 on both entry sides of a
  cell with no half-edge on K ∪ ςK).
* **Separation and oddness.** `no_common_cell_of_aboveLine`: a component above the mirror line and its raw mirror share
  no cell (`aboveLine_reflect`). `odd_of_connected_reflect`, `pairChange_support_odd`: the cells of ςK, hence all
  supporting cells, are odd when the cells of K are (reflection invariance of σ).
* **One arc per cell, DERIVED.** `parity_eq_zero_of_entry_sides_connected`: if both entry sides of a cell lie on one
  component, the certificate's cell equation and the constancy of certificate labels on components
  (`Certificate.constant_on_connected`) make the cell even. Hence `oneArcOn_of_connected_of_odd` (each cell of an
  all-odd component carries exactly one arc of it) and `pairChange_not_bothArcs`, which treats the cancelling
  both-arcs case explicitly: both entry sides on K, or both on ςK, force an even cell, against all-oddness; one on K
  and one on ςK would be a common cell, against the separation.
* **The run and half-column equations.** `positionCount_emod_two_of_alternatingSum` is the one step that reduces the
  SIGNED identity `alternatingSum L f = 0` modulo 2 (through the reviewed `alternatingSum_indicators_emod_two`); its
  pointwise inputs are `entryLabelSum_eq_one_of_changeMask` and `entryLabelSum_eq_zero_of_not_changeMask` (the
  reviewed `entryLabelSum_eq_mask_add_two_both` with no both-arcs cell). `columnChangeParity_eq_zero_of_label_balance`
  and `rowChangeParity_eq_zero_of_label_balance` take the signed balance as a hypothesis;
  `columnChangeParity_run_eq_zero` and `rowChangeParity_run_eq_zero` obtain it on every maximal run from
  admissibility (`column_run_label_balance`, `row_run_label_balance`: the two zero boundary labels come from
  `unvisited_zero` and cross-consistency); `columnChangeParity_half_column_eq_zero` obtains it on the half-column
  (u, 0), …, (u, L − 1) from `column_label_balance_of_zero_boundary`, with the lower zero at `axisHalfEdge u` (on the
  mirror line, so its component meets the line) and the upper zero from `unvisited_zero`. Every L : Nat, 0 included,
  and all integer coordinates are covered.
* **Corners.** `isCornerCell_reflect`: for a reflection-invariant V the raw reflection maps corner cells to corner
  cells (`neighbour_reflect`, `reflectSide_opposite`, injectivity of `reflectSide`).
  `not_isCornerCell_of_connected_reflect` transports the corner avoidance of K to ςK, and `pairChange_corner_zero`
  concludes that the paired change vanishes on every side of every corner cell (`pairChange_off`).

Scope: symbolic and certificate-level; no field is computed, and no return, reachability or second trajectory enters
any statement.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Labels of an arbitrary change -/

/-- **At a toggled cell exactly one entry side carries the change 1**: the toggle mask says that the two entry labels
differ (a closed table over `Parity`). -/
theorem entry_sides_of_changeMask (ε : Labels) (x : Cell) (hM : changeMask ε x) :
    (ε ⟨x, (entryPair (oddColour x)).1⟩ = 1 ∧ ε ⟨x, (entryPair (oddColour x)).2⟩ = 0) ∨
      (ε ⟨x, (entryPair (oddColour x)).1⟩ = 0 ∧ ε ⟨x, (entryPair (oddColour x)).2⟩ = 1) :=
  (by decide : ∀ a b : Parity, a ≠ b → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1))
    (ε ⟨x, (entryPair (oddColour x)).1⟩) (ε ⟨x, (entryPair (oddColour x)).2⟩) hM

/-- **With arc constancy and no cancelling both-arcs cell, the toggle mask is the set of cells with some side at 1.**
(→) A toggled cell has an entry side at 1 (`entry_sides_of_changeMask`). (←) A side at 1 puts the entry side of its
arc at 1 (`arcEntry_mem` and arc constancy); the other entry side is then 0, since the cell is not a both-arcs cell. -/
theorem changeMask_iff_exists_side_eq_one (σ : SymbolField) (ε : Labels) (x : Cell)
    (harc : ∀ q : LatticeHalfEdge, ε ((tiling σ).internal q) = ε q) (hnb : ¬ bothArcs ε x) :
    changeMask ε x ↔ ∃ s : Side, ε ⟨x, s⟩ = 1 := by
  constructor
  · intro hM
    rcases entry_sides_of_changeMask ε x hM with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨_, h1⟩
    · exact ⟨_, h2⟩
  · rintro ⟨s, hs⟩
    have ha : ε ⟨x, arcEntry (oddColour x) (tiling σ x) s⟩ = 1 := by
      rcases arcEntry_mem (oddColour x) (tiling σ x) s with h | h
      · rw [h]
        exact hs
      · rw [h]
        exact (harc ⟨x, s⟩).trans hs
    rcases (entry_iff_pair (oddColour x) _).mp (arcEntry_entry (oddColour x) (tiling σ x) s) with he | he
    · rw [he] at ha
      exact fun h => hnb ⟨ha, h.symm.trans ha⟩
    · rw [he] at ha
      exact fun h => hnb ⟨h.trans ha, ha⟩

/-- **A change supported on odd cells toggles only odd cells**: a toggled cell has an entry side at 1. -/
theorem changeMask_odd_of_support_odd (σ : SymbolField) (ε : Labels)
    (hsupp : ∀ (x : Cell) (s : Side), ε ⟨x, s⟩ = 1 → parity (σ x) = 1) :
    ∀ x : Cell, changeMask ε x → parity (σ x) = 1 := by
  intro x hM
  rcases entry_sides_of_changeMask ε x hM with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact hsupp x _ h1
  · exact hsupp x _ h2

/-- A label change with a half-edge at 1 is not the zero change. -/
theorem labels_ne_zero_of_eq_one (ε : Labels) (q : LatticeHalfEdge) (h : ε q = 1) : ε ≠ (fun _ => 0) :=
  fun hz => (by decide : (1 : Parity) ≠ 0) (h.symm.trans (congrFun hz q))

/-! ## The support of the paired change -/

/-- Where the paired change is 1, the half-edge lies on K or on ςK (no hypothesis: off both it is 0,
`pairChange_off`). -/
theorem connected_or_of_pairChange_eq_one (σ : SymbolField) (p q : LatticeHalfEdge) (h : pairChange σ p q = 1) :
    (tiling σ).CurveConnected p q ∨ (tiling σ).CurveConnected (reflectHalfEdge p) q := by
  by_cases h1 : (tiling σ).CurveConnected p q
  · exact Or.inl h1
  · by_cases h2 : (tiling σ).CurveConnected (reflectHalfEdge p) q
    · exact Or.inr h2
    · exact absurd ((pairChange_off h1 h2).symm.trans h) (by decide : ¬ ((0 : Parity) = 1))

/-- **Under distinctness the paired change is 1 exactly on K ∪ ςK** (`connected_or_of_pairChange_eq_one`,
`pairChange_of_connected`, `pairChange_of_connected_reflect`). -/
theorem pairChange_eq_one_iff (σ : SymbolField) (p : LatticeHalfEdge)
    (hd : ¬ (tiling σ).CurveConnected p (reflectHalfEdge p)) :
    ∀ q : LatticeHalfEdge, pairChange σ p q = 1 ↔
      ((tiling σ).CurveConnected p q ∨ (tiling σ).CurveConnected (reflectHalfEdge p) q) := by
  intro q
  constructor
  · exact connected_or_of_pairChange_eq_one σ p q
  · rintro (h | h)
    · exact pairChange_of_connected hd h
    · exact pairChange_of_connected_reflect hd h

/-- At a cell with no half-edge on K ∪ ςK the paired change is 0 on both entry sides (`pairChange_off`; no
hypothesis). -/
theorem pairChange_entry_sides_off (σ : SymbolField) (p : LatticeHalfEdge) :
    ∀ x : Cell, (∀ s : Side, ¬ (tiling σ).CurveConnected p ⟨x, s⟩ ∧
        ¬ (tiling σ).CurveConnected (reflectHalfEdge p) ⟨x, s⟩) →
      pairChange σ p ⟨x, (entryPair (oddColour x)).1⟩ = 0 ∧ pairChange σ p ⟨x, (entryPair (oddColour x)).2⟩ = 0 :=
  fun x h => ⟨pairChange_off (h (entryPair (oddColour x)).1).1 (h (entryPair (oddColour x)).1).2,
    pairChange_off (h (entryPair (oddColour x)).2).1 (h (entryPair (oddColour x)).2).2⟩

/-! ## Separation and oddness -/

/-- **A component above the mirror line and its raw mirror share no cell**: a half-edge of ςK at x reflects to a
half-edge of K at the image cell, which is above the line, so x is below it (`aboveLine_reflect`). -/
theorem no_common_cell_of_aboveLine (σ : SymbolField) (p : LatticeHalfEdge) (hρ : ReflInvariant σ)
    (habove : ∀ q : LatticeHalfEdge, (tiling σ).CurveConnected p q → AboveLine q) :
    ∀ (x : Cell) (s t : Side), (tiling σ).CurveConnected p ⟨x, s⟩ →
      ¬ (tiling σ).CurveConnected (reflectHalfEdge p) ⟨x, t⟩ := by
  intro x s t h1 h2
  have h3 := connected_reflect hρ h2
  rw [reflectHalfEdge_involutive] at h3
  have hbelow : ¬ AboveLine (⟨x, t⟩ : LatticeHalfEdge) := (aboveLine_reflect ⟨x, t⟩).mp (habove _ h3)
  exact hbelow (habove ⟨x, s⟩ h1)

/-- **The cells of ςK are odd when the cells of K are** (reflection invariance of σ). -/
theorem odd_of_connected_reflect (σ : SymbolField) (p : LatticeHalfEdge) (hρ : ReflInvariant σ)
    (hodd : ∀ (w : Cell) (s : Side), (tiling σ).CurveConnected p ⟨w, s⟩ → parity (σ w) = 1) :
    ∀ (w : Cell) (s : Side), (tiling σ).CurveConnected (reflectHalfEdge p) ⟨w, s⟩ → parity (σ w) = 1 := by
  intro w s h
  have h3 := connected_reflect hρ h
  rw [reflectHalfEdge_involutive] at h3
  have h4 : parity (σ (reflectCell w)) = 1 := hodd (reflectCell w) (reflectSide s) h3
  rw [hρ w] at h4
  exact h4

/-- **Every supporting cell of the paired change is odd** when the cells of K are: a half-edge at 1 lies on K or on
ςK (`connected_or_of_pairChange_eq_one`, `odd_of_connected_reflect`). -/
theorem pairChange_support_odd (σ : SymbolField) (p : LatticeHalfEdge) (hρ : ReflInvariant σ)
    (hodd : ∀ (w : Cell) (s : Side), (tiling σ).CurveConnected p ⟨w, s⟩ → parity (σ w) = 1) :
    ∀ (x : Cell) (s : Side), pairChange σ p ⟨x, s⟩ = 1 → parity (σ x) = 1 := by
  intro x s h
  rcases connected_or_of_pairChange_eq_one σ p ⟨x, s⟩ h with h1 | h1
  · exact hodd x s h1
  · exact odd_of_connected_reflect σ p hρ hodd x s h1

/-! ## One arc per cell, derived from the certificate -/

/-- **Both entry sides of a cell on one component make the cell even** (the cancelling both-arcs case): the labels of
a certificate are constant on components (`Certificate.constant_on_connected`), so the two entry labels are equal,
and the certificate's cell equation makes the symbol parity their sum, t + t = 0 (`parity_double`). -/
theorem parity_eq_zero_of_entry_sides_connected (σ : SymbolField) (V : Cell → Bool) (o : Parity)
    (C : Certificate σ V o) (r : LatticeHalfEdge) (x : Cell)
    (h1 : (tiling σ).CurveConnected r ⟨x, (entryPair (oddColour x)).1⟩)
    (h2 : (tiling σ).CurveConnected r ⟨x, (entryPair (oddColour x)).2⟩) : parity (σ x) = 0 := by
  rw [C.cell_equation x, ← C.constant_on_connected h1, ← C.constant_on_connected h2]
  exact parity_double (C.τ r)

/-- **Each cell of an all-odd component carries exactly one arc of it** (`OneArcOn`), DERIVED and not assumed: a side
of the cell on the component puts the entry side of its arc on it (`connected_arcEntry_iff`); if the other entry side
were on it as well, `parity_eq_zero_of_entry_sides_connected` would make the cell even. -/
theorem oneArcOn_of_connected_of_odd (σ : SymbolField) (V : Cell → Bool) (o : Parity) (p : LatticeHalfEdge)
    (C : Certificate σ V o)
    (hodd : ∀ (w : Cell) (s : Side), (tiling σ).CurveConnected p ⟨w, s⟩ → parity (σ w) = 1) :
    ∀ (x : Cell) (s : Side), (tiling σ).CurveConnected p ⟨x, s⟩ → OneArcOn σ p x := by
  intro x s h hiff
  have ha : (tiling σ).CurveConnected p ⟨x, arcEntry (oddColour x) (tiling σ x) s⟩ :=
    (connected_arcEntry_iff σ p x s).mpr h
  have hboth : (tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).1⟩ ∧
      (tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).2⟩ := by
    rcases (entry_iff_pair (oddColour x) _).mp (arcEntry_entry (oddColour x) (tiling σ x) s) with he | he
    · rw [he] at ha
      exact ⟨ha, hiff.mp ha⟩
    · rw [he] at ha
      exact ⟨hiff.mpr ha, ha⟩
  exact (by decide : ¬ ((0 : Parity) = 1))
    ((parity_eq_zero_of_entry_sides_connected σ V o C p x hboth.1 hboth.2).symm.trans (hodd x s h))

/-- **The paired change has no cancelling both-arcs cell**, the case treated explicitly. If both entry sides of x
carried 1, each would lie on K or on ςK (`connected_or_of_pairChange_eq_one`). Both on K, or both on ςK, make x even
(`parity_eq_zero_of_entry_sides_connected`), against the oddness of K and of ςK (`odd_of_connected_reflect`); one on
K and one on ςK make x a common cell of the two, against `no_common_cell_of_aboveLine`. -/
theorem pairChange_not_bothArcs (σ : SymbolField) (V : Cell → Bool) (o : Parity) (p : LatticeHalfEdge)
    (hρ : ReflInvariant σ) (C : Certificate σ V o)
    (habove : ∀ q : LatticeHalfEdge, (tiling σ).CurveConnected p q → AboveLine q)
    (hodd : ∀ (w : Cell) (s : Side), (tiling σ).CurveConnected p ⟨w, s⟩ → parity (σ w) = 1) :
    ∀ x : Cell, ¬ bothArcs (pairChange σ p) x := by
  intro x hb
  have k1 := connected_or_of_pairChange_eq_one σ p _ hb.1
  have k2 := connected_or_of_pairChange_eq_one σ p _ hb.2
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
  · exact (by decide : ¬ ((0 : Parity) = 1))
      ((parity_eq_zero_of_entry_sides_connected σ V o C p x k1 k2).symm.trans (hodd x _ k1))
  · exact no_common_cell_of_aboveLine σ p hρ habove x _ _ k1 k2
  · exact no_common_cell_of_aboveLine σ p hρ habove x _ _ k2 k1
  · exact (by decide : ¬ ((0 : Parity) = 1))
      ((parity_eq_zero_of_entry_sides_connected σ V o C (reflectHalfEdge p) x k1 k2).symm.trans
        (odd_of_connected_reflect σ p hρ hodd x _ k1))

/-! ## The run and half-column equations -/

/-- **The one reduction modulo 2.** If the SIGNED alternating sum of f vanishes, f is 1 where P holds and 0 elsewhere,
and Q never holds, then the number of positions with P plus the number with Q is even: the reviewed
`alternatingSum_indicators_emod_two` drops the signs modulo 2. -/
theorem positionCount_emod_two_of_alternatingSum (L : Nat) (P Q : Nat → Prop) (f : Nat → Int)
    (hP : ∀ a : Nat, P a → f a = 1) (hnP : ∀ a : Nat, ¬ P a → f a = 0) (hQ : ∀ a : Nat, ¬ Q a)
    (hbal : alternatingSum L f = 0) : (positionCount L P + positionCount L Q) % 2 = 0 := by
  have hf : ∀ a : Nat, (if P a then (1 : Int) else 0) + (if Q a then (1 : Int) else 0) = f a := by
    intro a
    rw [ite_eq_right (hQ a), Int.add_zero]
    by_cases h : P a
    · rw [ite_eq_left h, hP a h]
    · rw [ite_eq_right h, hnP a h]
  have h := alternatingSum_indicators_emod_two L P Q
  rw [congrArg (alternatingSum L) (funext hf), hbal] at h
  omega

/-- At a toggled cell that is not a both-arcs cell the entry-label sum is 1 (the reviewed
`entryLabelSum_eq_mask_add_two_both`). -/
theorem entryLabelSum_eq_one_of_changeMask (ε : Labels) (x : Cell) (hnb : ¬ bothArcs ε x)
    (hM : changeMask ε x) : (entryLabelSum ε x : Int) = 1 := by
  have h := entryLabelSum_eq_mask_add_two_both ε x
  rw [ite_eq_left hM, ite_eq_right hnb] at h
  omega

/-- At an untoggled cell that is not a both-arcs cell the entry-label sum is 0 (the reviewed
`entryLabelSum_eq_mask_add_two_both`). -/
theorem entryLabelSum_eq_zero_of_not_changeMask (ε : Labels) (x : Cell) (hnb : ¬ bothArcs ε x)
    (hM : ¬ changeMask ε x) : (entryLabelSum ε x : Int) = 0 := by
  have h := entryLabelSum_eq_mask_add_two_both ε x
  rw [ite_eq_right hM, ite_eq_right hnb] at h
  omega

/-- **A column parity from the signed balance**: if the alternating sum of the entry-label sums along the column
interval (j, y₀ + a), a < L, vanishes, and ε has no both-arcs cell and is supported on odd cells, then
`columnChangeParity σ ε j y₀ L = 0` (`columnChangeParity_eq_zero_iff`, `positionCount_emod_two_of_alternatingSum`). -/
theorem columnChangeParity_eq_zero_of_label_balance (σ : SymbolField) (ε : Labels) (j y₀ : Int) (L : Nat)
    (hnb : ∀ x : Cell, ¬ bothArcs ε x) (hsupp : ∀ (x : Cell) (s : Side), ε ⟨x, s⟩ = 1 → parity (σ x) = 1)
    (hbal : alternatingSum L (fun a => (entryLabelSum ε (j, y₀ + (a : Int)) : Int)) = 0) :
    columnChangeParity σ ε j y₀ L = 0 :=
  (columnChangeParity_eq_zero_iff σ ε j y₀ L).mpr
    (positionCount_emod_two_of_alternatingSum L
      (fun a => changeMask ε (j, y₀ + (a : Int)) ∧ parity (σ (j, y₀ + (a : Int))) = 1)
      (fun a => bothArcs ε (j, y₀ + (a : Int)))
      (fun a => (entryLabelSum ε (j, y₀ + (a : Int)) : Int))
      (fun _ hP => entryLabelSum_eq_one_of_changeMask ε _ (hnb _) hP.1)
      (fun _ hnP => entryLabelSum_eq_zero_of_not_changeMask ε _ (hnb _)
        (fun hM => hnP ⟨hM, changeMask_odd_of_support_odd σ ε hsupp _ hM⟩))
      (fun _ => hnb _) hbal)

/-- **A row parity from the signed balance**, the row form of `columnChangeParity_eq_zero_of_label_balance` along
(x₀ + a, y), a < L (`rowChangeParity_eq_zero_iff`). -/
theorem rowChangeParity_eq_zero_of_label_balance (σ : SymbolField) (ε : Labels) (x₀ y : Int) (L : Nat)
    (hnb : ∀ x : Cell, ¬ bothArcs ε x) (hsupp : ∀ (x : Cell) (s : Side), ε ⟨x, s⟩ = 1 → parity (σ x) = 1)
    (hbal : alternatingSum L (fun a => (entryLabelSum ε (x₀ + (a : Int), y) : Int)) = 0) :
    rowChangeParity σ ε x₀ y L = 0 :=
  (rowChangeParity_eq_zero_iff σ ε x₀ y L).mpr
    (positionCount_emod_two_of_alternatingSum L
      (fun a => changeMask ε (x₀ + (a : Int), y) ∧ parity (σ (x₀ + (a : Int), y)) = 1)
      (fun a => bothArcs ε (x₀ + (a : Int), y))
      (fun a => (entryLabelSum ε (x₀ + (a : Int), y) : Int))
      (fun _ hP => entryLabelSum_eq_one_of_changeMask ε _ (hnb _) hP.1)
      (fun _ hnP => entryLabelSum_eq_zero_of_not_changeMask ε _ (hnb _)
        (fun hM => hnP ⟨hM, changeMask_odd_of_support_odd σ ε hsupp _ hM⟩))
      (fun _ => hnb _) hbal)

/-- **Every maximal column run** (every L : Nat, 0 included, all integer coordinates): an admissible change with no
both-arcs cell, supported on odd cells, has `columnChangeParity` 0. The signed balance is the reviewed
`column_run_label_balance`, whose two zero boundary labels come from admissibility. -/
theorem columnChangeParity_run_eq_zero (σ : SymbolField) (V : Cell → Bool) (ε : Labels)
    (hε : AdmissibleChange σ V ε) (hnb : ∀ x : Cell, ¬ bothArcs ε x)
    (hsupp : ∀ (x : Cell) (s : Side), ε ⟨x, s⟩ = 1 → parity (σ x) = 1) :
    ∀ (L : Nat) (j y₀ : Int), MaximalColumnRun V j y₀ L → columnChangeParity σ ε j y₀ L = 0 :=
  fun L j y₀ hrun => columnChangeParity_eq_zero_of_label_balance σ ε j y₀ L hnb hsupp
    (column_run_label_balance σ V ε L j y₀ hε hrun)

/-- **Every maximal row run**, the row form of `columnChangeParity_run_eq_zero` (`row_run_label_balance`). -/
theorem rowChangeParity_run_eq_zero (σ : SymbolField) (V : Cell → Bool) (ε : Labels)
    (hε : AdmissibleChange σ V ε) (hnb : ∀ x : Cell, ¬ bothArcs ε x)
    (hsupp : ∀ (x : Cell) (s : Side), ε ⟨x, s⟩ = 1 → parity (σ x) = 1) :
    ∀ (L : Nat) (x₀ y : Int), MaximalRowRun V x₀ y L → rowChangeParity σ ε x₀ y L = 0 :=
  fun L x₀ y hrun => rowChangeParity_eq_zero_of_label_balance σ ε x₀ y L hnb hsupp
    (row_run_label_balance σ V ε L x₀ y hε hrun)

/-- **The half-column equations, stronger form**: for every column u and every L with (u, L) unvisited, the parity on
(u, 0), …, (u, L − 1) is 0. The lower boundary zero is at `axisHalfEdge u`, the south side of (u, 0), which lies on
the mirror line (`onMirrorLine_axisHalfEdge`), so that its component meets the line (`meetsLine_of_onLine`) and ε
vanishes there; the upper boundary zero is `unvisited_zero` of the admissible change at (u, L); the signed balance is
`column_label_balance_of_zero_boundary`. -/
theorem columnChangeParity_half_column_eq_zero (σ : SymbolField) (V : Cell → Bool) (ε : Labels)
    (hε : AdmissibleChange σ V ε) (hline : ∀ q : LatticeHalfEdge, MeetsLine (tiling σ) q → ε q = 0)
    (hnb : ∀ x : Cell, ¬ bothArcs ε x) (hsupp : ∀ (x : Cell) (s : Side), ε ⟨x, s⟩ = 1 → parity (σ x) = 1) :
    ∀ (u : Int) (L : Nat), V (u, (L : Int)) = false → columnChangeParity σ ε u 0 L = 0 := by
  intro u L hv
  have h0 : ε ⟨(u, 0), Side.south⟩ = 0 :=
    hline (axisHalfEdge u) (meetsLine_of_onLine (tiling σ) (axisHalfEdge u) (onMirrorLine_axisHalfEdge u))
  have hL : ε ⟨(u, 0 + (L : Int)), Side.south⟩ = 0 := by
    rw [Int.zero_add]
    exact hε.unvisited_zero (u, (L : Int)) hv Side.south
  exact columnChangeParity_eq_zero_of_label_balance σ ε u 0 L hnb hsupp
    (column_label_balance_of_zero_boundary σ ε L u 0 hε.cross_consistent hε.arc_constant h0 hL)

/-! ## Corners -/

/-- **For a reflection-invariant visited set the raw reflection maps corner cells to corner cells**: the image cell
is in V (hV), and the two absent adjacent neighbours reflect to two absent neighbours (`neighbour_reflect`) on sides
that are still distinct and not opposite (`reflectSide_opposite`, injectivity of `reflectSide`). -/
theorem isCornerCell_reflect (V : Cell → Bool) (hV : VisitedReflInvariant V) :
    ∀ x : Cell, IsCornerCell V x → IsCornerCell V (reflectCell x) := by
  rintro x ⟨hx, s, t, hst, hso, hs, ht⟩
  refine ⟨(hV x).trans hx, reflectSide s, reflectSide t, ?_, ?_, ?_, ?_⟩
  · exact fun h => hst ((reflectSide_involutive s).symm.trans
      ((congrArg reflectSide h).trans (reflectSide_involutive t)))
  · exact fun h => hso ((reflectSide_involutive s).symm.trans
      ((congrArg reflectSide (h.trans (reflectSide_opposite t))).trans (reflectSide_involutive t.opposite)))
  · exact (congrArg V (neighbour_reflect x s)).trans ((hV (neighbour x s)).trans hs)
  · exact (congrArg V (neighbour_reflect x t)).trans ((hV (neighbour x t)).trans ht)

/-- **The corner avoidance of K transported to ςK**: a cell of ςK reflects to a cell of K, and a corner cell reflects
to a corner cell (`isCornerCell_reflect`). -/
theorem not_isCornerCell_of_connected_reflect (σ : SymbolField) (V : Cell → Bool) (p : LatticeHalfEdge)
    (hρ : ReflInvariant σ) (hV : VisitedReflInvariant V)
    (hcorner : ∀ (w : Cell) (s : Side), (tiling σ).CurveConnected p ⟨w, s⟩ → ¬ IsCornerCell V w) :
    ∀ (w : Cell) (s : Side), (tiling σ).CurveConnected (reflectHalfEdge p) ⟨w, s⟩ → ¬ IsCornerCell V w := by
  intro w s h hw
  have h3 := connected_reflect hρ h
  rw [reflectHalfEdge_involutive] at h3
  exact hcorner (reflectCell w) (reflectSide s) h3 (isCornerCell_reflect V hV w hw)

/-- **The paired change vanishes on every side of every corner cell** of V: neither K nor ςK has a corner cell
(`pairChange_off`). -/
theorem pairChange_corner_zero (σ : SymbolField) (V : Cell → Bool) (p : LatticeHalfEdge)
    (hρ : ReflInvariant σ) (hV : VisitedReflInvariant V)
    (hcorner : ∀ (w : Cell) (s : Side), (tiling σ).CurveConnected p ⟨w, s⟩ → ¬ IsCornerCell V w) :
    ∀ x : Cell, IsCornerCell V x → ∀ s : Side, pairChange σ p ⟨x, s⟩ = 0 :=
  fun x hx s => pairChange_off (fun h => hcorner x s h hx)
    (fun h => not_isCornerCell_of_connected_reflect σ V p hρ hV hcorner x s h hx)

end TurmiteLean.Parity
