import TurmiteLean.Parity.Lookups
import TurmiteLean.Parity.CurvePeriod

/-!
# A finite presentation of the old stored domain cells(Γ_{i+1}) ∪ cells(Φ_i)

Node (1) of `M6_DEPENDENCY_GRAPH.md` traverses the T_{i+2} rotors on cells(Γ_{i+1}) ∪ cells(Φ_i) — the cells
of the stored collections `R.arcs1` and `R.arcsFos`. This module supplies a finite cell-list presentation of
that domain and its correctness relation, both defined from those two stored fields alone:

* `PresentsOld R D`: membership in the list `D` is membership of the stored domain
  `HasArc R.arcs1 x ∨ HasArc R.arcsFos x`. Order and duplicates are free (`presentsOld_of_mem_iff`,
  `presentsOld_dedup`); the correctness relation reads only the two stored fields.
* `budget D = 2 * D.length`: the traversal budget derived from the presentation — two directed states per
  listed cell, a conservative bound on the first directed period of Γ_{i+2} (proved in
  `PrefixReconstruction.lean`: every state of that period lies in a cell of the domain and a cell carries at
  most two states). No period of the future curve is supplied.
* The old domain lies in the material (`old_material`, so the T_{i+2} rotor is recoverable on it by K1 with
  the F0/F1 reconciliation) and in K2 (`old_k2`, so σ_{i+2} mod 2 is recoverable on it) — record-only facts.
* **Existence** (`exists_presentation`): every realising record of a block-aligned start admits a
  presentation, from the existing finiteness results — the origin cells of the stage field are finite
  (`originCells_finite`, `finiteOrigin_iter`) and, through the new finite-union argument
  `companionCells_finite`, the cells of the lap-(i+1) companions are finite (finitely many sites, four sides
  each, every component finite by `component_finite_of_finiteRotorSupport`). Nothing about the finiteness of
  the stored fossils is assumed; presentation data are never chosen from the future curve.
-/

namespace TurmiteLean.Parity
open Classical

/-- A finite cell-list presentation of cells(arcs1) ∪ cells(arcsFos): membership in the list is membership of
the stored domain. -/
def PresentsOld (R : StoredArcState) (D : List Cell) : Prop :=
  ∀ x, x ∈ D ↔ (HasArc R.arcs1 x ∨ HasArc R.arcsFos x)

/-- The traversal budget derived from a presentation: two directed states per listed cell. -/
def budget (D : List Cell) : Nat := 2 * D.length

/-! ## Ordering and duplicates -/

/-- Any list with the same membership presents the same domain (reorderings, duplicates added or removed). -/
theorem presentsOld_of_mem_iff {R : StoredArcState} {D D' : List Cell} (h : ∀ x, x ∈ D ↔ x ∈ D')
    (hD : PresentsOld R D) : PresentsOld R D' :=
  fun x => (h x).symm.trans (hD x)

theorem dedup_length_le : ∀ (l : List Cell), (dedup l).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
    unfold dedup
    by_cases h : a ∈ l
    · simp only [h, ↓reduceIte]
      have := dedup_length_le l
      simp only [List.length_cons]
      omega
    · simp only [h, ↓reduceIte, List.length_cons]
      have := dedup_length_le l
      omega

/-- Removing duplicates keeps the presentation and does not raise the budget. -/
theorem presentsOld_dedup {R : StoredArcState} {D : List Cell} (hD : PresentsOld R D) : PresentsOld R (dedup D) :=
  fun x => (mem_dedup D x).trans (hD x)

theorem budget_dedup_le (D : List Cell) : budget (dedup D) ≤ budget D := by
  unfold budget
  have := dedup_length_le D
  omega

/-! ## The old domain inside the material and inside K2 (record-only facts) -/

theorem old_material (R : StoredArcState) (x : Cell) (h : HasArc R.arcs1 x ∨ HasArc R.arcsFos x) :
    R.Material x := by
  rcases h with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem old_k2 (R : StoredArcState) (x : Cell) (h : HasArc R.arcs1 x ∨ HasArc R.arcsFos x) :
    R.erase.K2Dom x := by
  rcases h with h | h
  · exact Or.inr (Or.inl ((hasArc_iff_arcCells R.arcs1 x).mp h))
  · have hf : ArcCells (arcHalfEdges R.arcsFos) x := (hasArc_iff_arcCells R.arcsFos x).mp h
    by_cases h0 : ArcCells (arcHalfEdges R.arcs0) x
    · exact Or.inl h0
    · by_cases h1 : ArcCells (arcHalfEdges R.arcs1) x
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨hf, h0, h1⟩)

theorem presented_old {R : StoredArcState} {D : List Cell} (hD : PresentsOld R D) {x : Cell} (hx : x ∈ D) :
    HasArc R.arcs1 x ∨ HasArc R.arcsFos x :=
  (hD x).mp hx

theorem presented_material {R : StoredArcState} {D : List Cell} (hD : PresentsOld R D) {x : Cell} (hx : x ∈ D) :
    R.Material x :=
  old_material R x (presented_old hD hx)

theorem presented_k2 {R : StoredArcState} {D : List Cell} (hD : PresentsOld R D) {x : Cell} (hx : x ∈ D) :
    R.erase.K2Dom x :=
  old_k2 R x (presented_old hD hx)

/-- On the material the T_{i+2} rotor is recoverable: no missing geometry on the presented domain. -/
theorem recoverRotor2_isSome_of_material (R : StoredArcState) (x : Cell) (hm : R.Material x) :
    ∃ r, R.recoverRotor2 x = some r := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (R.recoverTile_isSome x hm)
  unfold StoredArcState.recoverRotor2 StoredArcState.recoverRotor1 StoredArcState.recoverRotor
  rw [ht]
  exact ⟨_, rfl⟩

theorem presented_rotor2 {R : StoredArcState} {D : List Cell} (hD : PresentsOld R D) {x : Cell} (hx : x ∈ D) :
    ∃ r, R.recoverRotor2 x = some r :=
  recoverRotor2_isSome_of_material R x (presented_material hD hx)

/-! ## Existence of a presentation for every realising record -/

/-- A finite carrier from any list containing the set. -/
theorem finitePorts_of_list {P : Cell → Prop} (L : List Cell) (h : ∀ x, P x → x ∈ L) :
    FinitePorts {x : Cell // P x} := by
  refine ⟨L.filterMap (fun a => if hp : P a then some ⟨a, hp⟩ else none), ?_⟩
  rintro ⟨x, hx⟩
  apply List.mem_filterMap.mpr
  refine ⟨x, h x hx, ?_⟩
  simp [hx]

/-- **The cells of the attached companions are finite** under finite rotor support: finitely many sites (origin
cells), four sides each, and every curve component finite. -/
theorem companionCells_finite (σ : SymbolField) (hs : FiniteRotorSupport σ) :
    FinitePorts {w : Cell // CompanionCell σ w} := by
  obtain ⟨l0, hl0⟩ := originCells_finite σ (finiteOrigin_of_finiteRotorSupport hs)
  have hcomp : ∀ (x : Cell) (u : Side), ∃ L : List LatticeHalfEdge,
      ∀ q, (tiling σ).CurveConnected ⟨x, u⟩ q → q ∈ L := by
    intro x u
    obtain ⟨L, hL⟩ := component_finite_of_finiteRotorSupport hs ⟨x, u⟩
    exact ⟨L.map Subtype.val, fun q hq => List.mem_map.mpr ⟨⟨q, hq⟩, hL _, rfl⟩⟩
  let comp : Cell → Side → List LatticeHalfEdge := fun x u => Classical.choose (hcomp x u)
  have hcompSpec : ∀ x u q, (tiling σ).CurveConnected ⟨x, u⟩ q → q ∈ comp x u :=
    fun x u => Classical.choose_spec (hcomp x u)
  apply finitePorts_of_list (l0.flatMap (fun x =>
    [Side.north, Side.east, Side.south, Side.west].flatMap (fun u => (comp x.val u).map (fun q => q.cell))))
  rintro w ⟨s, x, u, ⟨hc1, _, _⟩, hconn⟩
  have hx : 0 < visitCount σ x := by omega
  apply List.mem_flatMap.mpr
  refine ⟨⟨x, hx⟩, hl0 _, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨u, by cases u <;> simp, ?_⟩
  exact List.mem_map.mpr ⟨⟨w, s⟩, hcompSpec x u ⟨w, s⟩ hconn, rfl⟩

/-- **Every realising record of a block-aligned start admits a presentation.** -/
theorem exists_presentation {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) : ∃ D : List Cell, PresentsOld R D := by
  have h1 : FinitePorts {x : Cell // HasArc R.arcs1 x} := by
    apply finitePorts_mono (Q := fun x => 0 < visitCount (lapIter (i + 1) σ₀) x)
    · intro x hx
      exact (gammaCell_iff _ x).mp ((hR.hasArc1_iff x).mp hx)
    · exact originCells_finite _ (finiteOrigin_iter (i + 1) σ₀ hb.finiteRotorSupport)
  have h2 : FinitePorts {x : Cell // HasArc R.arcsFos x} := by
    apply finitePorts_mono (Q := fun x => CompanionCell (lapIter (i + 1) σ₀) x)
    · intro x hx
      exact (hR.hasArcFos_iff x).mp hx
    · exact companionCells_finite _ (finiteRotorSupport_iter (i + 1) σ₀ hb.finiteRotorSupport)
  obtain ⟨l, hl⟩ := finitePorts_or h1 h2
  refine ⟨l.map Subtype.val, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨⟨y, hy⟩, _, hyx⟩ := List.mem_map.mp hx
    simp only at hyx
    rw [← hyx]
    exact hy
  · intro hx
    exact List.mem_map.mpr ⟨⟨x, hx⟩, hl _, rfl⟩

end TurmiteLean.Parity
