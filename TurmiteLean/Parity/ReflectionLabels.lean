import TurmiteLean.Parity.ChangeClassification
import TurmiteLean.Parity.ReflectionLap

/-!
# Reflection of certificate labels and the reflection criterion for admissible changes

For a reflection-invariant symbol field σ (`ReflInvariant σ`, with ς the reviewed `reflectCell`). The raw reflection
of half-edges `reflectHalfEdge` REVERSES entry status (`isEntry_reflect`); the entry-preserving representative
`reflectEntry = cross ∘ reflectHalfEdge` keeps it (`isEntry_reflectEntry`). The two are kept apart throughout.

* **Label reflection** (`Certificate.τ_reflect`, arbitrary origin label o, arbitrary visited set V): every certificate
  label satisfies C.τ (ς q) = C.τ q. DERIVED: the reflected label function q ↦ C.τ (ς q) satisfies the four
  hypotheses of the reviewed `labels_unique` for σ — cross consistency (`cross_reflect`), arc constancy
  (`internal_reflect`), the reflected cell equation (the reflected entry sides of `reflectCell x` are opposite sides,
  hence on different arcs, `reflect_entrySides_different_arcs`, so `Certificate.cell_equation_arcs` applies at the
  image cell) and the reflected origin condition (`reflectHalfEdge_axis`: the raw image of the axis edge is its
  cross-partner). Label symmetry is not assumed, and no visited-set hypothesis enters: `labels_unique` never uses
  visitedness. `Certificate.τ_reflectEntry` is the entry-preserving form.
* **The reflection criterion** (`reflInvariant_changedField_iff`, arbitrary o): for a base certificate C of (σ, V, o)
  and an admissible change δ, `ReflInvariant (changedField σ δ) ↔ ∀ q, δ (reflectHalfEdge q) = δ q`. The forward
  direction uses C (label reflection of C and of the changed certificate); the backward direction reads the parity
  change at the image cell on the reflected entry sides (`labels_two_arcs`). The `reflectEntry` form
  (`reflInvariant_changedField_iff_entry`) follows from cross consistency (`reflectEntry_invariant_iff`).
* **The three cell classes are mirrored** (σ reflection-invariant): `gammaCell_reflect`, `gammaCell_lap_reflect`, and,
  through `attachedAt_reflect` and `onCompanion_reflect`, the companion cells (`companionCell_reflect`); at
  `lapSymbols σ` (`lapSymbols_reflect`) these give the next-stage companions, `onCompanion_lap_reflect` and
  `companionCell_lap_reflect`.
* **Reflecting an admissible change** (`AdmissibleChange.reflect`): under `ReflInvariant σ` and
  `VisitedReflInvariant V` (the latter only for the unvisited clause) the change q ↦ δ (ς q) is admissible. The
  reflection-compatible admissible changes are closed under addition (`reflection_compatible_add`): changes on
  several mirror orbits combine.
* **The classification at origin label 1, specialised** (`reflection_classification_iff`): a reflection-invariant σ'
  carrying a certificate with the same V and origin label 1, the same FULL rotor field and the same complete stored
  stage record is exactly `changedField σ δ` for an admissible, reflection-invariant δ. The converse bundle
  `reflection_classification_converse` adds the reflection invariance of δ := C.τ + C'.τ to the reviewed
  `classification_converse`.

Scope. Certificate-level statements for arbitrary σ, V (and o where stated): no block alignment, actual history,
return or request enters any binder. Full rotor fields, full records and visited sets are assumed where the
classification needs them, never agreement on a finite query footprint. Reflection compatibility constrains the
certified alternatives; it is NOT presented as sufficient for reachability, and nothing here asserts that an
alternative is a return, occurs on R or supplies a recovery procedure.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Side bookkeeping -/

/-- The two entry sides of a checkerboard colour are opposite sides. -/
theorem entryPair_snd_opposite (b : Bool) : (entryPair b).2 = ((entryPair b).1).opposite := by
  cases b <;> rfl

/-- The raw reflections of the two entry sides of a cell lie on different arcs of ANY tile at the image cell:
they are opposite sides (`entryPair_snd_opposite`, `reflectSide_opposite`), hence distinct and not tile mates
(`Tile.noncrossing_partner`). At the image cell they are exit sides (`isEntry_reflect`). -/
theorem reflect_entrySides_different_arcs (b : Bool) (t : Tile) :
    reflectSide (entryPair b).2 ≠ reflectSide (entryPair b).1 ∧
      reflectSide (entryPair b).2 ≠ t.mate (reflectSide (entryPair b).1) := by
  have heq : reflectSide (entryPair b).2 = (reflectSide (entryPair b).1).opposite := by
    rw [entryPair_snd_opposite, reflectSide_opposite]
  rw [heq]
  exact ⟨Side.opposite_ne _, fun h => Tile.noncrossing_partner t _ h.symm⟩

/-! ## Reflection invariance of certificate labels -/

/-- **Certificate labels are reflection-invariant** for a reflection-invariant symbol field, an ARBITRARY origin
label o and an arbitrary visited set V. Derived, not assumed: the reflected label function q ↦ C.τ (ς q) is
cross-consistent (`cross_reflect`), constant along the tile arcs (`internal_reflect`), satisfies the cell equation
of σ — at x it reads C.τ on the two reflected entry sides of `reflectCell x`, which lie on different arcs there
(`reflect_entrySides_different_arcs`), so `Certificate.cell_equation_arcs` at the image cell and σ (ς x) = σ x give
it — and takes the value o on the axis edge (`reflectHalfEdge_axis`, cross consistency, `origin_label`). The
reviewed `labels_unique` then identifies it with C.τ. V is unconstrained because `labels_unique` never uses
visitedness. -/
theorem Certificate.τ_reflect {σ : SymbolField} {V : Cell → Bool} {o : Parity} (hρ : ReflInvariant σ)
    (C : Certificate σ V o) (q : LatticeHalfEdge) : C.τ (reflectHalfEdge q) = C.τ q := by
  have hcross : ∀ p, C.τ (reflectHalfEdge (cross p)) = C.τ (reflectHalfEdge p) := fun p => by
    rw [← cross_reflect, C.cross_consistent]
  have harc : ∀ p, C.τ (reflectHalfEdge ((tiling σ).internal p)) = C.τ (reflectHalfEdge p) := fun p => by
    rw [← internal_reflect hρ, C.arc_constant]
  have hcell : ∀ x, parity (σ x) = C.τ (reflectHalfEdge ⟨x, (entryPair (oddColour x)).1⟩) +
      C.τ (reflectHalfEdge ⟨x, (entryPair (oddColour x)).2⟩) := fun x => by
    obtain ⟨hu, hm⟩ := reflect_entrySides_different_arcs (oddColour x) (tiling σ (reflectCell x))
    rw [← hρ x]
    exact C.cell_equation_arcs (reflectCell x) _ _ hu hm
  have horigin : C.τ (reflectHalfEdge axisEdge) = o := by
    rw [reflectHalfEdge_axis, C.cross_consistent, C.origin_label]
  have h := labels_unique (τ₁ := fun p => C.τ (reflectHalfEdge p)) hcross C.cross_consistent harc C.arc_constant
    hcell C.cell_equation horigin C.origin_label
  exact congrFun h q

/-- The same on the entry-preserving representative (`reflectEntry q = cross (reflectHalfEdge q)`, cross
consistency). -/
theorem Certificate.τ_reflectEntry {σ : SymbolField} {V : Cell → Bool} {o : Parity} (hρ : ReflInvariant σ)
    (C : Certificate σ V o) (q : LatticeHalfEdge) : C.τ (reflectEntry q) = C.τ q := by
  show C.τ (cross (reflectHalfEdge q)) = C.τ q
  rw [C.cross_consistent, Certificate.τ_reflect hρ C q]

/-! ## The reflection criterion for admissible changes -/

/-- For a label function constant along the tile arcs of `tiling σ`, the sum over any two sides of different arcs
of x is the sum over the two entry sides (the labels-only reasoning of `labels_cell_equation_arcs`). -/
theorem labels_two_arcs {σ : SymbolField} {δ : Labels} (harc : ∀ p, δ ((tiling σ).internal p) = δ p) (x : Cell)
    (s u : Side) (hu : u ≠ s) (hm : u ≠ (tiling σ x).mate s) :
    δ ⟨x, s⟩ + δ ⟨x, u⟩ = δ ⟨x, (entryPair (oddColour x)).1⟩ + δ ⟨x, (entryPair (oddColour x)).2⟩ := by
  rw [labels_arcEntry harc x s, labels_arcEntry harc x u]
  rcases arcEntry_pair (oddColour x) (tiling σ x) s u hu hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, parity_add_comm]

/-- **The reflection criterion** (arbitrary origin label o). For a reflection-invariant σ, a certificate C of
(σ, V, o) and an admissible change δ: the changed field is reflection-invariant exactly when δ takes equal values on
every half-edge and its raw reflection. (→) the changed certificate's labels C.τ + δ are reflection-invariant
(`Certificate.τ_reflect` for the changed field) and so are C's, so δ's are — this direction uses C. (←) the changed
symbol at the image cell has the rotor of σ (ς x) = σ x and the parity of σ x plus δ on the two arcs of the image
cell, which δ's arc constancy lets one read on the two reflected entry sides (`labels_two_arcs`), where δ agrees with
its values at x; a symbol is determined by its rotor and parity (`symbol_eq_of_rotor_parity`). -/
theorem reflInvariant_changedField_iff {σ : SymbolField} {V : Cell → Bool} {o : Parity} {δ : Labels}
    (hρ : ReflInvariant σ) (C : Certificate σ V o) (hδ : AdmissibleChange σ V δ) :
    ReflInvariant (changedField σ δ) ↔ ∀ q, δ (reflectHalfEdge q) = δ q := by
  constructor
  · intro h q
    have h1 : C.τ (reflectHalfEdge q) + δ (reflectHalfEdge q) = C.τ q + δ q :=
      Certificate.τ_reflect h (changedCertificate C hδ) q
    rw [Certificate.τ_reflect hρ C q] at h1
    exact parity_add_left_cancel h1
  · intro h x
    apply symbol_eq_of_rotor_parity
    · rw [rotorOf_changedField, rotorOf_changedField, hρ x]
    · have h1 : δ ⟨reflectCell x, reflectSide (entryPair (oddColour x)).1⟩ = δ ⟨x, (entryPair (oddColour x)).1⟩ :=
        h ⟨x, (entryPair (oddColour x)).1⟩
      have h2 : δ ⟨reflectCell x, reflectSide (entryPair (oddColour x)).2⟩ = δ ⟨x, (entryPair (oddColour x)).2⟩ :=
        h ⟨x, (entryPair (oddColour x)).2⟩
      obtain ⟨hu, hm⟩ := reflect_entrySides_different_arcs (oddColour x) (tiling σ (reflectCell x))
      have hkey : δ ⟨reflectCell x, (entryPair (oddColour (reflectCell x))).1⟩ +
          δ ⟨reflectCell x, (entryPair (oddColour (reflectCell x))).2⟩ =
          δ ⟨x, (entryPair (oddColour x)).1⟩ + δ ⟨x, (entryPair (oddColour x)).2⟩ := by
        rw [← labels_two_arcs hδ.arc_constant (reflectCell x) _ _ hu hm, h1, h2]
      rw [parity_changedField, parity_changedField, hρ x, parity_add_assoc, parity_add_assoc, hkey]

/-- Reflection invariance on raw images and on entry-preserving images are equivalent for a cross-consistent
label function (`reflectEntry q = cross (reflectHalfEdge q)`). -/
theorem reflectEntry_invariant_iff {δ : Labels} (hc : ∀ p, δ (cross p) = δ p) :
    (∀ q, δ (reflectEntry q) = δ q) ↔ ∀ q, δ (reflectHalfEdge q) = δ q := by
  constructor
  · intro h q
    have h' : δ (cross (reflectHalfEdge q)) = δ q := h q
    rw [hc] at h'
    exact h'
  · intro h q
    show δ (cross (reflectHalfEdge q)) = δ q
    rw [hc, h]

/-- **The reflection criterion, entry-preserving form**: from the criterion and the cross consistency of δ. -/
theorem reflInvariant_changedField_iff_entry {σ : SymbolField} {V : Cell → Bool} {o : Parity} {δ : Labels}
    (hρ : ReflInvariant σ) (C : Certificate σ V o) (hδ : AdmissibleChange σ V δ) :
    ReflInvariant (changedField σ δ) ↔ ∀ q, δ (reflectEntry q) = δ q :=
  (reflInvariant_changedField_iff hρ C hδ).trans (reflectEntry_invariant_iff hδ.cross_consistent).symm

/-- **Reflection-compatible admissible changes are closed under addition**: changes on several mirror orbits can be
made at once (with `AdmissibleChange.add`), so the classification below is not restricted to one orbit. -/
theorem reflection_compatible_add {σ : SymbolField} {V : Cell → Bool} {δ δ' : Labels}
    (hδ : AdmissibleChange σ V δ) (hδ' : AdmissibleChange σ V δ') (hs : ∀ q, δ (reflectHalfEdge q) = δ q)
    (hs' : ∀ q, δ' (reflectHalfEdge q) = δ' q) :
    AdmissibleChange σ V (fun q => δ q + δ' q) ∧
      ∀ q, δ (reflectHalfEdge q) + δ' (reflectHalfEdge q) = δ q + δ' q :=
  ⟨hδ.add hδ', fun q => by rw [hs q, hs' q]⟩

/-! ## Symmetry of the three cell classes -/

section Classes
variable {σ : SymbolField}

/-- The cells of the origin curve are mirrored (`visitCount_reflect`, `gammaCell_iff`). -/
theorem gammaCell_reflect (hρ : ReflInvariant σ) (x : Cell) : GammaCell σ (reflectCell x) ↔ GammaCell σ x := by
  rw [gammaCell_iff, gammaCell_iff, visitCount_reflect hρ x]

/-- The cells of the next origin curve are mirrored (`lapSymbols_reflect`). -/
theorem gammaCell_lap_reflect (hρ : ReflInvariant σ) (x : Cell) :
    GammaCell (lapSymbols σ) (reflectCell x) ↔ GammaCell (lapSymbols σ) x :=
  gammaCell_reflect (lapSymbols_reflect hρ) x

/-- Attachment sites are mirrored, the other-arc side reflected with the cell. -/
theorem attachedAt_reflect (hρ : ReflInvariant σ) (x : Cell) (u : Side) :
    AttachedAt σ (reflectCell x) (reflectSide u) ↔ AttachedAt σ x u := by
  show (visitCount σ (reflectCell x) = 1 ∧ Exchanged σ (reflectCell x) ∧
      ¬ OnGamma σ ⟨reflectCell x, reflectSide u⟩) ↔ (visitCount σ x = 1 ∧ Exchanged σ x ∧ ¬ OnGamma σ ⟨x, u⟩)
  rw [visitCount_reflect hρ x, exchanged_reflect hρ x, onGamma_reflect_side hρ x (reflectSide u),
    reflectSide_involutive]

/-- Companion half-edges are mirrored (the witness site is reflected; `connected_reflect`). -/
theorem onCompanion_reflect (hρ : ReflInvariant σ) (p : LatticeHalfEdge) :
    OnCompanion σ (reflectHalfEdge p) ↔ OnCompanion σ p := by
  constructor
  · rintro ⟨x, u, ha, hc⟩
    have h := connected_reflect hρ hc
    rw [reflectHalfEdge_involutive] at h
    exact ⟨reflectCell x, reflectSide u, (attachedAt_reflect hρ x u).mpr ha, h⟩
  · rintro ⟨x, u, ha, hc⟩
    exact ⟨reflectCell x, reflectSide u, (attachedAt_reflect hρ x u).mpr ha, connected_reflect hρ hc⟩

/-- Companion cells are mirrored. -/
theorem companionCell_reflect (hρ : ReflInvariant σ) (x : Cell) :
    CompanionCell σ (reflectCell x) ↔ CompanionCell σ x := by
  constructor
  · rintro ⟨s, hs⟩
    have h : OnCompanion σ ⟨reflectCell (reflectCell x), reflectSide s⟩ :=
      (onCompanion_reflect hρ ⟨reflectCell x, s⟩).mpr hs
    rw [reflectCell_involutive] at h
    exact ⟨reflectSide s, h⟩
  · rintro ⟨s, hs⟩
    exact ⟨reflectSide s, (onCompanion_reflect hρ ⟨x, s⟩).mpr hs⟩

/-- The companion half-edges attached by the lap of `lapSymbols σ` are mirrored. -/
theorem onCompanion_lap_reflect (hρ : ReflInvariant σ) (p : LatticeHalfEdge) :
    OnCompanion (lapSymbols σ) (reflectHalfEdge p) ↔ OnCompanion (lapSymbols σ) p :=
  onCompanion_reflect (lapSymbols_reflect hρ) p

/-- **The next-stage companion cells are mirrored**: the cells of `CompanionCell (lapSymbols σ)`. -/
theorem companionCell_lap_reflect (hρ : ReflInvariant σ) (x : Cell) :
    CompanionCell (lapSymbols σ) (reflectCell x) ↔ CompanionCell (lapSymbols σ) x :=
  companionCell_reflect (lapSymbols_reflect hρ) x

end Classes

/-! ## Reflecting an admissible change -/

/-- **The reflection of an admissible change is admissible**, for a reflection-invariant σ and a reflection-invariant
visited set V. Clause by clause: cross consistency by `cross_reflect`; arc constancy by `internal_reflect` (uses
hρ); the unvisited clause by `hV` — its ONLY use; the three zero clauses by the symmetry of `GammaCell σ`,
`GammaCell (lapSymbols σ)` and `CompanionCell (lapSymbols σ)` (uses hρ). -/
theorem AdmissibleChange.reflect {σ : SymbolField} {V : Cell → Bool} {δ : Labels} (hρ : ReflInvariant σ)
    (hV : VisitedReflInvariant V) (hδ : AdmissibleChange σ V δ) :
    AdmissibleChange σ V (fun q => δ (reflectHalfEdge q)) := by
  refine ⟨fun p => ?_, fun p => ?_, fun x hx s => ?_, fun x hx s => ?_, fun x hx s => ?_, fun x hx s => ?_⟩
  · show δ (reflectHalfEdge (cross p)) = δ (reflectHalfEdge p)
    rw [← cross_reflect, hδ.cross_consistent]
  · show δ (reflectHalfEdge ((tiling σ).internal p)) = δ (reflectHalfEdge p)
    rw [← internal_reflect hρ, hδ.arc_constant]
  · exact hδ.unvisited_zero (reflectCell x) ((hV x).trans hx) (reflectSide s)
  · exact hδ.gamma_zero (reflectCell x) ((gammaCell_reflect hρ x).mpr hx) (reflectSide s)
  · exact hδ.next_gamma_zero (reflectCell x) ((gammaCell_lap_reflect hρ x).mpr hx) (reflectSide s)
  · exact hδ.companion_zero (reflectCell x) ((companionCell_lap_reflect hρ x).mpr hx) (reflectSide s)

/-! ## The classification at origin label 1, specialised to reflection-invariant alternatives -/

/-- **The reflection-compatible classification** (origin label 1). For a reflection-invariant σ, a certificate
`C : Certificate σ V 1` and a symbol field σ': σ' is reflection-invariant, carries a certificate with the same
visited set V and origin label 1, has the same FULL rotor field and the same complete stored stage record as σ,
exactly when σ' = `changedField σ δ` for an admissible change δ that takes equal values on every half-edge and its
raw reflection. From the reviewed `classification_iff` and the reflection criterion; δ may change any number of
curves, in particular several mirror orbits at once. Not a footprint statement (full rotors, the full record and
the one visited set V are assumed); not a classification of reachable states. -/
theorem reflection_classification_iff {σ : SymbolField} {V : Cell → Bool} (hρ : ReflInvariant σ)
    (C : Certificate σ V 1) (σ' : SymbolField) :
    (ReflInvariant σ' ∧ Nonempty (Certificate σ' V 1) ∧ (∀ x, rotorOf (σ' x) = rotorOf (σ x)) ∧
        stageRecord σ V = stageRecord σ' V) ↔
      ∃ δ, AdmissibleChange σ V δ ∧ (∀ q, δ (reflectHalfEdge q) = δ q) ∧ σ' = changedField σ δ := by
  constructor
  · rintro ⟨hρ', hC', hrot, hrec⟩
    obtain ⟨δ, hδ, rfl⟩ := (classification_iff C σ').mp ⟨hC', hrot, hrec⟩
    exact ⟨δ, hδ, (reflInvariant_changedField_iff hρ C hδ).mp hρ', rfl⟩
  · rintro ⟨δ, hδ, hsym, rfl⟩
    exact ⟨(reflInvariant_changedField_iff hρ C hδ).mpr hsym, (classification_iff C _).mpr ⟨δ, hδ, rfl⟩⟩

/-- **The converse bundle for two reflection-invariant certified fields** (origin label 1): the reviewed
`classification_converse` plus reflection invariance of the label difference δ := C.τ + C'.τ, from
`Certificate.τ_reflect` applied to both certificates (this direction does not need the criterion). -/
theorem reflection_classification_converse {σ σ' : SymbolField} {V : Cell → Bool} (C : Certificate σ V 1)
    (C' : Certificate σ' V 1) (hρ : ReflInvariant σ) (hρ' : ReflInvariant σ')
    (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)) (hrec : stageRecord σ V = stageRecord σ' V) :
    AdmissibleChange σ V (fun q => C.τ q + C'.τ q) ∧
      (∀ q, C.τ (reflectHalfEdge q) + C'.τ (reflectHalfEdge q) = C.τ q + C'.τ q) ∧
      σ' = changedField σ (fun q => C.τ q + C'.τ q) ∧ ∀ q, C'.τ q = C.τ q + (C.τ q + C'.τ q) := by
  obtain ⟨h1, h2, h3⟩ := classification_converse C C' hrot hrec
  exact ⟨h1, fun q => by rw [Certificate.τ_reflect hρ C q, Certificate.τ_reflect hρ' C' q], h2, h3⟩

end TurmiteLean.Parity
