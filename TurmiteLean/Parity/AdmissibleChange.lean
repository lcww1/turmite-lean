import TurmiteLean.Parity.CertificateUniqueness

/-!
# Admissible label changes: simultaneous changes of several curve labels

A label change δ on the half-edges of the fixed tiling of σ is **admissible** for the visited set V
(`AdmissibleChange σ V δ`) when it is consistent across physical edges, constant along the tile arcs of `tiling σ`,
and zero on every half-edge of every unvisited cell and of every cell of `GammaCell σ`, `GammaCell (lapSymbols σ)`
or `CompanionCell (lapSymbols σ)`. Hence δ is constant on every curve component (`constant_on_connected`) and
vanishes on every curve meeting one of those cells: it changes the labels of visited curves that avoid them, and it
may change SEVERAL such curves at once — δ is not restricted to one component, to a finite list of components or to
a mirror pair, and admissible changes are closed under addition (`AdmissibleChange.add`).

**The construction, for an arbitrary origin label o.** The toggle mask `changeMask δ x` holds exactly when the two
entry sides of x (one per arc, `entryPair`) carry different changes; the changed field `changedField σ δ` is the
reviewed `toggleOn σ (changeMask δ)`, and the changed labels are `changedLabels C δ q = C.τ q + δ q`. If both arcs
of a cell carry the change 1, the two changes cancel in the mask and the cell is not toggled
(`not_changeMask_of_both`, `changedField_of_both`); in every case the parity changes by the sum of the two arc
changes (`parity_changedField`). For a certificate C of (σ, V, o) and an admissible δ:

* the rotor field and the tiling are unchanged (`rotorOf_changedField`, `tiling_changedField`);
* the complete stored stage record is unchanged, the dependent N and π included (`stageRecord_changedField`): the
  reviewed `stageRecord_toggleOn` is applied with its three hypotheses DERIVED from admissibility —
  `changeMask_visitCount_zero` from `gamma_zero`, `changeMask_visitCount_lap_zero` from `next_gamma_zero`,
  `changeMask_not_companion` from `companion_zero`; no record equality is assumed;
* every certificate field holds (`changed_cross_consistent`, `changed_arc_constant`, `changed_cell_equation`,
  `changed_unvisited`), and the origin condition is DERIVED from the zero condition on the cells of the current
  origin curve — the origin cell (0, 0) is one of them (`changed_origin`); no certificate validity is assumed;
* `changedCertificate C hδ : Certificate (changedField σ δ) V o`, whose label at EVERY half-edge is C.τ q + δ q
  (`changedCertificate_τ`); `simultaneous_change` bundles the four conclusions.

By uniqueness, every certificate of the changed field with the origin label o carries the changed labels, whatever
its visited set (`changedCertificate_unique`), and distinct admissible changes give distinct fields
(`changedField_injective`). The zero change gives σ and C.τ back (`admissible_zero`, `changedField_zero`,
`changedLabels_zero`); δ := `memInd σ p` under `StageAnchorFree` is admissible (`memInd_admissible`), its mask is
the reviewed one-arc set (`changeMask_memInd`), so the construction recovers the reviewed single-component twin:
`changedField_memInd`, `changedLabels_memInd`, `changedCertificate_memInd_τ`.

These are certificate-level statements about certified stage states. Nothing here asserts that a changed field is a
reachable return, that it occurs on R, or that any operational procedure recovers a label.
-/

namespace TurmiteLean.Parity

/-! ## Parity identities (finite tables) -/

/-- Two parities differ exactly when their sum is one (a four-case table). -/
theorem parity_ne_iff_add_eq_one (a b : Parity) : a ≠ b ↔ a + b = 1 := by
  revert a b; decide

/-- Cancelling a common left summand (an eight-case table). -/
theorem parity_add_left_cancel {a b c : Parity} (h : a + b = a + c) : b = c := by
  revert a b c; decide

open Classical

/-! ## Admissible changes, the toggle mask and the changed field -/

/-- **An admissible label change** for the symbol field σ and the visited set V: a parity change δ on the
half-edges, consistent across physical edges, constant along the tile arcs of the fixed tiling `tiling σ`, and zero
on every half-edge of every unvisited cell and of every cell of `GammaCell σ`, `GammaCell (lapSymbols σ)` or
`CompanionCell (lapSymbols σ)`. No restriction to one component, a finite list or a mirror pair. -/
structure AdmissibleChange (σ : SymbolField) (V : Cell → Bool) (δ : Labels) : Prop where
  /-- Consistency across physical edges. -/
  cross_consistent : ∀ p, δ (cross p) = δ p
  /-- Constancy along the tile arcs of `tiling σ`. -/
  arc_constant : ∀ p, δ ((tiling σ).internal p) = δ p
  /-- Zero on every half-edge of every unvisited cell. -/
  unvisited_zero : ∀ x, V x = false → ∀ s, δ ⟨x, s⟩ = 0
  /-- Zero on every half-edge of every cell of the current origin curve. -/
  gamma_zero : ∀ x, GammaCell σ x → ∀ s, δ ⟨x, s⟩ = 0
  /-- Zero on every half-edge of every cell of the next origin curve. -/
  next_gamma_zero : ∀ x, GammaCell (lapSymbols σ) x → ∀ s, δ ⟨x, s⟩ = 0
  /-- Zero on every half-edge of every cell of a companion attached by the lap of `lapSymbols σ`. -/
  companion_zero : ∀ x, CompanionCell (lapSymbols σ) x → ∀ s, δ ⟨x, s⟩ = 0

/-- The toggle mask of a label change: the cells whose two entry sides (one per arc) carry different changes. -/
def changeMask (δ : Labels) (x : Cell) : Prop :=
  δ ⟨x, (entryPair (oddColour x)).1⟩ ≠ δ ⟨x, (entryPair (oddColour x)).2⟩

/-- The changed field: bit 0 toggled by the reviewed `toggleOn` exactly on the toggle mask. -/
noncomputable def changedField (σ : SymbolField) (δ : Labels) : SymbolField :=
  toggleOn σ (changeMask δ)

/-- The changed labels: the original label plus the change, at every half-edge. -/
def changedLabels {σ : SymbolField} {V : Cell → Bool} {o : Parity} (C : Certificate σ V o) (δ : Labels) : Labels :=
  fun q => C.τ q + δ q

theorem changeMask_iff (δ : Labels) (x : Cell) :
    changeMask δ x ↔ δ ⟨x, (entryPair (oddColour x)).1⟩ + δ ⟨x, (entryPair (oddColour x)).2⟩ = 1 :=
  parity_ne_iff_add_eq_one (δ ⟨x, (entryPair (oddColour x)).1⟩) (δ ⟨x, (entryPair (oddColour x)).2⟩)

/-- The mask indicator is the sum, modulo 2, of the changes on the two entry sides. -/
theorem changeMask_indicator (δ : Labels) (x : Cell) :
    (if changeMask δ x then (1 : Parity) else 0) =
      δ ⟨x, (entryPair (oddColour x)).1⟩ + δ ⟨x, (entryPair (oddColour x)).2⟩ := by
  by_cases h : changeMask δ x
  · rw [ite_eq_left h]
    exact ((changeMask_iff δ x).mp h).symm
  · rw [ite_eq_right h]
    have he : δ ⟨x, (entryPair (oddColour x)).1⟩ = δ ⟨x, (entryPair (oddColour x)).2⟩ :=
      Classical.byContradiction h
    rw [he, parity_double]

/-- **The cancelling case.** If both arcs of x carry the change 1, the two changes cancel in the toggle mask: x is
not toggled. -/
theorem not_changeMask_of_both {δ : Labels} {x : Cell} (h₁ : δ ⟨x, (entryPair (oddColour x)).1⟩ = 1)
    (h₂ : δ ⟨x, (entryPair (oddColour x)).2⟩ = 1) : ¬ changeMask δ x :=
  fun h => h (h₁.trans h₂.symm)

theorem changedField_of {σ : SymbolField} {δ : Labels} {x : Cell} (h : changeMask δ x) :
    changedField σ δ x = flip0 (σ x) :=
  toggleOn_of σ h

theorem changedField_of_not {σ : SymbolField} {δ : Labels} {x : Cell} (h : ¬ changeMask δ x) :
    changedField σ δ x = σ x :=
  toggleOn_of_not σ h

/-- In the cancelling case the cell keeps its symbol. -/
theorem changedField_of_both (σ : SymbolField) {δ : Labels} {x : Cell} (h₁ : δ ⟨x, (entryPair (oddColour x)).1⟩ = 1)
    (h₂ : δ ⟨x, (entryPair (oddColour x)).2⟩ = 1) : changedField σ δ x = σ x :=
  changedField_of_not (not_changeMask_of_both h₁ h₂)

/-- The parity changes by the sum of the changes on the two arcs (0 in the cancelling case). -/
theorem parity_changedField (σ : SymbolField) (δ : Labels) (x : Cell) :
    parity (changedField σ δ x) =
      parity (σ x) + δ ⟨x, (entryPair (oddColour x)).1⟩ + δ ⟨x, (entryPair (oddColour x)).2⟩ := by
  show parity (toggleOn σ (changeMask δ) x) = _
  rw [parity_toggleOn, changeMask_indicator, parity_add_assoc]

/-- The rotor field is unchanged. -/
theorem rotorOf_changedField (σ : SymbolField) (δ : Labels) (x : Cell) :
    rotorOf (changedField σ δ x) = rotorOf (σ x) :=
  rotorOf_toggleOn σ (changeMask δ) x

/-- The tiling is unchanged. -/
theorem tiling_changedField (σ : SymbolField) (δ : Labels) : tiling (changedField σ δ) = tiling σ :=
  tiling_toggleOn σ (changeMask δ)

/-! ## Admissible changes are curve-constant and closed under addition -/

section Admissible
variable {σ : SymbolField} {V : Cell → Bool}

/-- An admissible change is constant along every curve component of `tiling σ`. -/
theorem AdmissibleChange.constant_on_connected {δ : Labels} (hδ : AdmissibleChange σ V δ) {p q : LatticeHalfEdge}
    (h : (tiling σ).CurveConnected p q) : δ p = δ q := by
  induction h with
  | refl => rfl
  | segment _ ih => exact ih.trans (hδ.cross_consistent _).symm
  | repairing _ ih => exact ih.trans (hδ.arc_constant _).symm

/-- The sum of two admissible changes is admissible: changes on several curves can be combined. -/
theorem AdmissibleChange.add {δ δ' : Labels} (hδ : AdmissibleChange σ V δ) (hδ' : AdmissibleChange σ V δ') :
    AdmissibleChange σ V (fun q => δ q + δ' q) := by
  refine ⟨fun p => ?_, fun p => ?_, fun x hx s => ?_, fun x hx s => ?_, fun x hx s => ?_, fun x hx s => ?_⟩
  · show δ (cross p) + δ' (cross p) = δ p + δ' p
    rw [hδ.cross_consistent, hδ'.cross_consistent]
  · show δ ((tiling σ).internal p) + δ' ((tiling σ).internal p) = δ p + δ' p
    rw [hδ.arc_constant, hδ'.arc_constant]
  · show δ ⟨x, s⟩ + δ' ⟨x, s⟩ = 0
    rw [hδ.unvisited_zero x hx s, hδ'.unvisited_zero x hx s, parity_add_zero]
  · show δ ⟨x, s⟩ + δ' ⟨x, s⟩ = 0
    rw [hδ.gamma_zero x hx s, hδ'.gamma_zero x hx s, parity_add_zero]
  · show δ ⟨x, s⟩ + δ' ⟨x, s⟩ = 0
    rw [hδ.next_gamma_zero x hx s, hδ'.next_gamma_zero x hx s, parity_add_zero]
  · show δ ⟨x, s⟩ + δ' ⟨x, s⟩ = 0
    rw [hδ.companion_zero x hx s, hδ'.companion_zero x hx s, parity_add_zero]

/-! ## The hypotheses of `stageRecord_toggleOn`, derived from admissibility -/

/-- No cell of the toggle mask lies on the current origin curve (from `gamma_zero`). -/
theorem changeMask_visitCount_zero {δ : Labels} (hδ : AdmissibleChange σ V δ) :
    ∀ x, changeMask δ x → visitCount σ x = 0 :=
  fun x hx => (not_gammaCell_iff σ x).mp fun hg =>
    hx ((hδ.gamma_zero x hg (entryPair (oddColour x)).1).trans (hδ.gamma_zero x hg (entryPair (oddColour x)).2).symm)

/-- No cell of the toggle mask lies on the next origin curve (from `next_gamma_zero`). -/
theorem changeMask_visitCount_lap_zero {δ : Labels} (hδ : AdmissibleChange σ V δ) :
    ∀ x, changeMask δ x → visitCount (lapSymbols σ) x = 0 :=
  fun x hx => (not_gammaCell_iff (lapSymbols σ) x).mp fun hg =>
    hx ((hδ.next_gamma_zero x hg (entryPair (oddColour x)).1).trans
      (hδ.next_gamma_zero x hg (entryPair (oddColour x)).2).symm)

/-- No companion cell of the lap of `lapSymbols σ` is in the toggle mask (from `companion_zero`). -/
theorem changeMask_not_companion {δ : Labels} (hδ : AdmissibleChange σ V δ) :
    ∀ x, CompanionCell (lapSymbols σ) x → ¬ changeMask δ x :=
  fun x hc hx => hx ((hδ.companion_zero x hc (entryPair (oddColour x)).1).trans
    (hδ.companion_zero x hc (entryPair (oddColour x)).2).symm)

/-- **The complete stored stage record is unchanged**, the dependent N and π included: the reviewed
`stageRecord_toggleOn` with its three hypotheses derived from admissibility (no record equality assumed). -/
theorem stageRecord_changedField {δ : Labels} (hδ : AdmissibleChange σ V δ) :
    stageRecord (changedField σ δ) V = stageRecord σ V :=
  stageRecord_toggleOn σ (changeMask δ) V (changeMask_visitCount_zero hδ) (changeMask_visitCount_lap_zero hδ)
    (changeMask_not_companion hδ)

/-! ## The changed certificate, field by field, for an arbitrary origin label -/

theorem changed_cross_consistent {o : Parity} {δ : Labels} (C : Certificate σ V o) (hδ : AdmissibleChange σ V δ)
    (q : LatticeHalfEdge) : changedLabels C δ (cross q) = changedLabels C δ q := by
  show C.τ (cross q) + δ (cross q) = C.τ q + δ q
  rw [C.cross_consistent, hδ.cross_consistent]

theorem changed_arc_constant {o : Parity} {δ : Labels} (C : Certificate σ V o) (hδ : AdmissibleChange σ V δ)
    (q : LatticeHalfEdge) :
    changedLabels C δ ((tiling (changedField σ δ)).internal q) = changedLabels C δ q := by
  rw [tiling_changedField]
  show C.τ ((tiling σ).internal q) + δ ((tiling σ).internal q) = C.τ q + δ q
  rw [C.arc_constant, hδ.arc_constant]

/-- The cell equation of the changed pair: the parity changes by the mask indicator, which is the sum of the two
arc changes (`changeMask_indicator`). It holds for every δ. -/
theorem changed_cell_equation {o : Parity} (C : Certificate σ V o) (δ : Labels) (x : Cell) :
    parity (changedField σ δ x) =
      changedLabels C δ ⟨x, (entryPair (oddColour x)).1⟩ + changedLabels C δ ⟨x, (entryPair (oddColour x)).2⟩ := by
  show parity (toggleOn σ (changeMask δ) x) =
    (C.τ ⟨x, (entryPair (oddColour x)).1⟩ + δ ⟨x, (entryPair (oddColour x)).1⟩) +
      (C.τ ⟨x, (entryPair (oddColour x)).2⟩ + δ ⟨x, (entryPair (oddColour x)).2⟩)
  rw [parity_toggleOn, C.cell_equation x, changeMask_indicator,
    parity_add_add_comm (C.τ ⟨x, (entryPair (oddColour x)).1⟩) (C.τ ⟨x, (entryPair (oddColour x)).2⟩)
      (δ ⟨x, (entryPair (oddColour x)).1⟩) (δ ⟨x, (entryPair (oddColour x)).2⟩)]

/-- **The origin condition, derived**: the origin cell (0, 0) carries the axis edge, which lies on the current
origin curve, so it is a cell of `GammaCell σ` and `gamma_zero` makes the change vanish on the axis edge. -/
theorem changed_origin {o : Parity} {δ : Labels} (C : Certificate σ V o) (hδ : AdmissibleChange σ V δ) :
    changedLabels C δ axisEdge = o := by
  have h0 : δ axisEdge = 0 := hδ.gamma_zero (0, 0) ⟨.south, onGamma_axis σ⟩ .south
  show C.τ axisEdge + δ axisEdge = o
  rw [h0, C.origin_label, parity_add_zero]

theorem changed_unvisited {o : Parity} {δ : Labels} (C : Certificate σ V o) (hδ : AdmissibleChange σ V δ) (x : Cell)
    (hx : V x = false) (s : Side) : changedLabels C δ ⟨x, s⟩ = 0 := by
  show C.τ ⟨x, s⟩ + δ ⟨x, s⟩ = 0
  rw [C.unvisited_zero x hx s, hδ.unvisited_zero x hx s, parity_add_zero]

/-- **The changed certificate** of the exact Lean class `Certificate (changedField σ δ) V o`, for an arbitrary
origin label o, built field by field. -/
def changedCertificate {o : Parity} {δ : Labels} (C : Certificate σ V o) (hδ : AdmissibleChange σ V δ) :
    Certificate (changedField σ δ) V o where
  τ := changedLabels C δ
  cross_consistent := changed_cross_consistent C hδ
  arc_constant := changed_arc_constant C hδ
  cell_equation := changed_cell_equation C δ
  origin_label := changed_origin C hδ
  unvisited_zero := changed_unvisited C hδ

/-- **The label formula at EVERY half-edge**: the changed label is the original label plus the change. -/
theorem changedCertificate_τ {o : Parity} {δ : Labels} (C : Certificate σ V o) (hδ : AdmissibleChange σ V δ)
    (q : LatticeHalfEdge) : (changedCertificate C hδ).τ q = C.τ q + δ q :=
  rfl

/-- By uniqueness, every certificate of the changed field with the same origin label carries the changed labels,
whatever its visited set. -/
theorem changedCertificate_unique {o : Parity} {δ : Labels} (C : Certificate σ V o) (hδ : AdmissibleChange σ V δ)
    {V' : Cell → Bool} (C' : Certificate (changedField σ δ) V' o) : C'.τ = changedLabels C δ :=
  Certificate.τ_unique C' (changedCertificate C hδ)

/-- **Distinct admissible changes give distinct fields** (by uniqueness): if two admissible changes produce the
same changed field, the two changed label functions are labels of that field with the origin label o, hence equal,
so the changes are equal. -/
theorem changedField_injective {o : Parity} {δ δ' : Labels} (C : Certificate σ V o) (hδ : AdmissibleChange σ V δ)
    (hδ' : AdmissibleChange σ V δ') (h : changedField σ δ = changedField σ δ') : δ = δ' := by
  have harc : ∀ q, changedLabels C δ' ((tiling (changedField σ δ)).internal q) = changedLabels C δ' q := by
    rw [h]
    exact changed_arc_constant C hδ'
  have hcell : ∀ x, parity (changedField σ δ x) =
      changedLabels C δ' ⟨x, (entryPair (oddColour x)).1⟩ + changedLabels C δ' ⟨x, (entryPair (oddColour x)).2⟩ := by
    rw [h]
    exact changed_cell_equation C δ'
  have hlab := labels_unique (changed_cross_consistent C hδ) (changed_cross_consistent C hδ')
    (changed_arc_constant C hδ) harc (changed_cell_equation C δ) hcell (changed_origin C hδ) (changed_origin C hδ')
  funext q
  exact parity_add_left_cancel (congrFun hlab q)

end Admissible

/-- **Simultaneous change of curve labels** (arbitrary origin label o). For a certificate C of (σ, V, o) and an
admissible change δ, the changed field has the same rotor field, the same tiling and the same complete stored stage
record as σ, and carries a certificate of the exact Lean class with the same visited set and origin label whose label
at every half-edge is C.τ q + δ q. -/
theorem simultaneous_change (σ : SymbolField) (V : Cell → Bool) (o : Parity) (C : Certificate σ V o) (δ : Labels)
    (hδ : AdmissibleChange σ V δ) :
    (∀ x, rotorOf (changedField σ δ x) = rotorOf (σ x)) ∧ tiling (changedField σ δ) = tiling σ ∧
      stageRecord (changedField σ δ) V = stageRecord σ V ∧
      ∃ C' : Certificate (changedField σ δ) V o, ∀ q, C'.τ q = C.τ q + δ q :=
  ⟨rotorOf_changedField σ δ, tiling_changedField σ δ, stageRecord_changedField hδ, changedCertificate C hδ,
    changedCertificate_τ C hδ⟩

/-! ## The zero change -/

/-- The zero change is admissible. -/
theorem admissible_zero (σ : SymbolField) (V : Cell → Bool) : AdmissibleChange σ V (fun _ => 0) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem changeMask_zero (x : Cell) : ¬ changeMask (fun _ => 0) x :=
  fun h => h rfl

/-- The zero change gives σ back. -/
theorem changedField_zero (σ : SymbolField) : changedField σ (fun _ => 0) = σ :=
  funext fun x => changedField_of_not (changeMask_zero x)

/-- The zero change gives C's labels back. -/
theorem changedLabels_zero {σ : SymbolField} {V : Cell → Bool} {o : Parity} (C : Certificate σ V o) :
    changedLabels C (fun _ => 0) = C.τ :=
  funext fun q => parity_add_zero (C.τ q)

/-! ## The single-component construction recovered -/

/-- Under `StageAnchorFree`, the membership indicator of the component of p is an admissible change (the zero
clauses because the component meets no unvisited cell and none of the three cell classes). -/
theorem memInd_admissible {σ : SymbolField} {V : Cell → Bool} {p : LatticeHalfEdge} (hK : StageAnchorFree σ V p) :
    AdmissibleChange σ V (memInd σ p) :=
  ⟨memInd_cross σ p, memInd_internal σ p,
    fun x hx s => memInd_of_not σ p ⟨x, s⟩ (not_connected_of_unvisited hK hx s),
    fun x hx s => memInd_of_not σ p ⟨x, s⟩ (fun h => (hK x s h).2.1 hx),
    fun x hx s => memInd_of_not σ p ⟨x, s⟩ (fun h => (hK x s h).2.2.1 hx),
    fun x hx s => memInd_of_not σ p ⟨x, s⟩ (fun h => (hK x s h).2.2.2 hx)⟩

/-- The toggle mask of the membership indicator is the reviewed one-arc set (a cell with both arcs on the component
is the cancelling case). -/
theorem changeMask_memInd (σ : SymbolField) (p : LatticeHalfEdge) (x : Cell) :
    changeMask (memInd σ p) x ↔ OneArcOn σ p x := by
  show memInd σ p ⟨x, (entryPair (oddColour x)).1⟩ ≠ memInd σ p ⟨x, (entryPair (oddColour x)).2⟩ ↔
    ¬ ((tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).1⟩ ↔
      (tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).2⟩)
  by_cases h1 : (tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).1⟩ <;>
    by_cases h2 : (tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).2⟩
  · rw [memInd_of σ p _ h1, memInd_of σ p _ h2]
    exact ⟨fun h => absurd rfl h, fun h => absurd ⟨fun _ => h2, fun _ => h1⟩ h⟩
  · rw [memInd_of σ p _ h1, memInd_of_not σ p _ h2]
    exact ⟨fun _ h => h2 (h.mp h1), fun _ => by decide⟩
  · rw [memInd_of_not σ p _ h1, memInd_of σ p _ h2]
    exact ⟨fun _ h => h1 (h.mpr h2), fun _ => by decide⟩
  · rw [memInd_of_not σ p _ h1, memInd_of_not σ p _ h2]
    exact ⟨fun h => absurd rfl h, fun h => absurd ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩ h⟩

theorem changeMask_memInd_eq (σ : SymbolField) (p : LatticeHalfEdge) : changeMask (memInd σ p) = OneArcOn σ p :=
  funext fun x => propext (changeMask_memInd σ p x)

/-- The construction at δ := `memInd σ p` is the reviewed component toggle. -/
theorem changedField_memInd (σ : SymbolField) (p : LatticeHalfEdge) :
    changedField σ (memInd σ p) = toggleComponent σ p := by
  show toggleOn σ (changeMask (memInd σ p)) = toggleOn σ (OneArcOn σ p)
  rw [changeMask_memInd_eq]

theorem changedLabels_memInd {σ : SymbolField} {V : Cell → Bool} {o : Parity} (C : Certificate σ V o)
    (p : LatticeHalfEdge) : changedLabels C (memInd σ p) = toggledLabels C p :=
  rfl

/-- The changed certificate at δ := `memInd σ p` has the labels of the reviewed toggled certificate. -/
theorem changedCertificate_memInd_τ {σ : SymbolField} {V : Cell → Bool} {o : Parity} (C : Certificate σ V o)
    {p : LatticeHalfEdge} (hK : StageAnchorFree σ V p) :
    (changedCertificate C (memInd_admissible hK)).τ = (toggledCertificate C hK).τ :=
  rfl

end TurmiteLean.Parity
