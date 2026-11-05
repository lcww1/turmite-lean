import TurmiteLean.Parity.ReflectionLabels
import TurmiteLean.Parity.AxisIncidence

/-!
# The geometric separation, the symmetric pair and the single-component exclusion

* **The geometric separation, for any configuration T** (no reflection invariance). `AboveLine p` (the cell of p lies
  in a row ≥ 0) is exchanged by the raw reflection (`aboveLine_reflect`), kept by a tile arc (`aboveLine_internal`)
  and kept by a crossing off the mirror line (`aboveLine_cross_of_not_onMirrorLine`). Hence the half-plane is
  preserved along every connection from a component that does not meet the line
  (`aboveLine_iff_of_connected_not_meetsLine`, by induction on the connection), and such a component contains
  neither the raw reflection of its representative (`not_connected_reflect_of_not_meetsLine`) nor its
  entry-preserving image (`not_connected_reflectEntry_of_not_meetsLine`). Distinctness is derived, not assumed; no
  convexity or planar fact is used.
* **Reflected anchor-freeness** (`StageAnchorFree.reflect`), for σ and V reflection-invariant.
* **The paired change** `pairChange σ p q = memInd σ p q + memInd σ (reflectHalfEdge p) q`, from the reviewed
  membership indicators: admissible (`pairChange_admissible`) and reflection-invariant (`pairChange_reflect`). Under
  distinctness, hd : ¬ CurveConnected p (ς p), it is 1 on both members of the pair (`pairChange_of_connected`,
  `pairChange_of_connected_reflect`, `pairChange_self`, `pairChange_reflect_self`); off their union it is 0
  (`pairChange_off`, no distinctness needed). **The self-mirror case** (`pairChange_self_mirror`): when the
  component contains its raw image the two indicators coincide and cancel, the change is zero and the field is σ
  itself (`changedField_pairChange_self_mirror`); this is NOT a label flip.
* **The symmetric certified alternative** (`symmetric_alternative`, arbitrary origin label o): a reflection-invariant
  field with the same full rotor field, tiling, visited set (V, by construction) and complete stored record as σ, a
  certificate whose label at every half-edge is C.τ q + pairChange σ p q, and a symbol field different from σ. For a
  component avoiding the line the paired change vanishes on every component meeting the line
  (`pairChange_zero_of_meetsLine`), so the alternative keeps C's labels there
  (`symmetric_alternative_labels_on_line`; `symmetric_alternative_of_not_meetsLine` derives hd).
* **The exclusion by symmetry** (`toggleComponent_not_reflInvariant`,
  `toggleComponent_not_reflInvariant_of_not_meetsLine`): the single-component twin of a component distinct from its
  mirror is not reflection-invariant (the criterion, with a base certificate). An exclusion by symmetry, not a
  classification of reachable states; nothing is said about the returns of any start.

Scope. Certificate-level, for arbitrary σ, V and o: no block alignment, actual history, return or request enters any
binder. The symmetric alternative is a certified field, not a return. Reflection compatibility is not presented as
sufficient for reachability, and excluding single paired twins does not settle determination on R.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The mirror line under the raw reflection -/

/-- The raw reflection preserves membership of the mirror line (`midpoint_reflect`: v = −1 ↔ −2 − v = −1). -/
theorem onMirrorLine_reflect (p : LatticeHalfEdge) : OnMirrorLine (reflectHalfEdge p) ↔ OnMirrorLine p := by
  show (midpoint (reflectHalfEdge p)).2 = -1 ↔ (midpoint p).2 = -1
  rw [midpoint_reflect]
  show -2 - (midpoint p).2 = -1 ↔ (midpoint p).2 = -1
  omega

/-- For a reflection-invariant σ, a component meets the mirror line exactly when its raw mirror image does. -/
theorem meetsLine_reflect {σ : SymbolField} (hρ : ReflInvariant σ) (p : LatticeHalfEdge) :
    MeetsLine (tiling σ) (reflectHalfEdge p) ↔ MeetsLine (tiling σ) p := by
  constructor
  · rintro ⟨q, hq, hl⟩
    have h := connected_reflect hρ hq
    rw [reflectHalfEdge_involutive] at h
    exact ⟨reflectHalfEdge q, h, (onMirrorLine_reflect q).mpr hl⟩
  · rintro ⟨q, hq, hl⟩
    exact ⟨reflectHalfEdge q, connected_reflect hρ hq, (onMirrorLine_reflect q).mpr hl⟩

/-! ## The geometric separation, for any configuration -/

/-- The raw reflection exchanges the two half-planes (rows y and −1 − y). -/
theorem aboveLine_reflect (p : LatticeHalfEdge) : AboveLine (reflectHalfEdge p) ↔ ¬ AboveLine p := by
  show 0 ≤ -1 - p.cell.2 ↔ ¬ (0 ≤ p.cell.2)
  omega

/-- A tile arc stays in its cell. -/
theorem aboveLine_internal (T : Configuration) (p : LatticeHalfEdge) : AboveLine (T.internal p) ↔ AboveLine p :=
  Iff.rfl

/-- Crossing a physical edge off the mirror line keeps the half-plane: a north step from row −1 and a south step from
row 0 are exactly the crossings of the line. -/
theorem aboveLine_cross_of_not_onMirrorLine (p : LatticeHalfEdge) (h : ¬ OnMirrorLine p) :
    AboveLine (cross p) ↔ AboveLine p := by
  obtain ⟨⟨x, y⟩, s⟩ := p
  cases s
  · have h' : ¬ (2 * y + 1 = -1) := h
    show 0 ≤ y + 1 ↔ 0 ≤ y
    omega
  · exact Iff.rfl
  · have h' : ¬ (2 * y - 1 = -1) := h
    show 0 ≤ y - 1 ↔ 0 ≤ y
    omega
  · exact Iff.rfl

/-- **Half-plane preservation along a connection avoiding the line**: in any configuration, if the component of p
does not meet the mirror line then every half-edge connected to p lies on p's side of it. By induction on the
connection: a tile arc keeps the cell; a crossing keeps the half-plane because the crossed half-edge, being on the
component, is not on the line. No distinctness, convexity or planar fact is assumed. -/
theorem aboveLine_iff_of_connected_not_meetsLine (T : Configuration) {p q : LatticeHalfEdge}
    (h : T.CurveConnected p q) (hm : ¬ MeetsLine T p) : (AboveLine q ↔ AboveLine p) := by
  induction h with
  | refl => exact Iff.rfl
  | @segment r hr ih =>
    show AboveLine (cross r) ↔ AboveLine p
    exact (aboveLine_cross_of_not_onMirrorLine r (fun hl => hm (meetsLine_of_mem T hr hl))).trans ih
  | @repairing r _ ih =>
    show AboveLine (T.internal r) ↔ AboveLine p
    exact (aboveLine_internal T r).trans ih

/-- **The geometric separation**: in any configuration, a component that does not meet the mirror line does not
contain the raw reflection of its representative (the two lie on opposite sides, `aboveLine_reflect`). -/
theorem not_connected_reflect_of_not_meetsLine (T : Configuration) (p : LatticeHalfEdge) (hm : ¬ MeetsLine T p) :
    ¬ T.CurveConnected p (reflectHalfEdge p) := by
  intro h
  have h1 := aboveLine_iff_of_connected_not_meetsLine T h hm
  rw [aboveLine_reflect] at h1
  by_cases ha : AboveLine p
  · exact h1.mpr ha ha
  · exact ha (h1.mp ha)

/-- The same for the entry-preserving representative, which is connected to the raw image by one crossing. -/
theorem not_connected_reflectEntry_of_not_meetsLine (T : Configuration) (p : LatticeHalfEdge)
    (hm : ¬ MeetsLine T p) : ¬ T.CurveConnected p (reflectEntry p) := by
  intro h
  exact not_connected_reflect_of_not_meetsLine T p hm ((connected_cross_iff T p (reflectHalfEdge p)).mp h)

/-! ## Anchor-freeness of the reflected component -/

/-- **The reflected component is anchor-free** when the component is, for a reflection-invariant σ and a
reflection-invariant visited set V: each cell of the reflected component is the image of a cell of the component,
and visitedness (hV) and the three cell classes (hρ) are mirrored. -/
theorem StageAnchorFree.reflect {σ : SymbolField} {V : Cell → Bool} {p : LatticeHalfEdge} (hρ : ReflInvariant σ)
    (hV : VisitedReflInvariant V) (hK : StageAnchorFree σ V p) : StageAnchorFree σ V (reflectHalfEdge p) := by
  intro w s hw
  have hw' := connected_reflect hρ hw
  rw [reflectHalfEdge_involutive] at hw'
  obtain ⟨hv, h0, h1, h2⟩ := hK (reflectCell w) (reflectSide s) hw'
  exact ⟨(hV w).symm.trans hv, fun hg => h0 ((gammaCell_reflect hρ w).mpr hg),
    fun hg => h1 ((gammaCell_lap_reflect hρ w).mpr hg), fun hc => h2 ((companionCell_lap_reflect hρ w).mpr hc)⟩

/-! ## The paired change -/

/-- **The paired label change** of the component of p and its raw mirror image: the sum of the two reviewed
membership indicators. -/
noncomputable def pairChange (σ : SymbolField) (p : LatticeHalfEdge) : Labels :=
  fun q => memInd σ p q + memInd σ (reflectHalfEdge p) q

/-- Membership indicators and the raw reflection, for a reflection-invariant σ. -/
theorem memInd_reflect {σ : SymbolField} (hρ : ReflInvariant σ) (p q : LatticeHalfEdge) :
    memInd σ p (reflectHalfEdge q) = memInd σ (reflectHalfEdge p) q := by
  by_cases h : (tiling σ).CurveConnected p (reflectHalfEdge q)
  · have h' := connected_reflect hρ h
    rw [reflectHalfEdge_involutive] at h'
    rw [memInd_of σ p _ h, memInd_of σ _ q h']
  · have h' : ¬ (tiling σ).CurveConnected (reflectHalfEdge p) q := by
      intro hc
      have hc' := connected_reflect hρ hc
      rw [reflectHalfEdge_involutive] at hc'
      exact h hc'
    rw [memInd_of_not σ p _ h, memInd_of_not σ _ q h']

/-- **The paired change is reflection-invariant.** -/
theorem pairChange_reflect {σ : SymbolField} (hρ : ReflInvariant σ) (p q : LatticeHalfEdge) :
    pairChange σ p (reflectHalfEdge q) = pairChange σ p q := by
  show memInd σ p (reflectHalfEdge q) + memInd σ (reflectHalfEdge p) (reflectHalfEdge q) =
    memInd σ p q + memInd σ (reflectHalfEdge p) q
  rw [memInd_reflect hρ p q, memInd_reflect hρ (reflectHalfEdge p) q, reflectHalfEdge_involutive, parity_add_comm]

/-- **The paired change is admissible** (`AdmissibleChange.add` of the two reviewed indicators; the mirror
component is anchor-free by `StageAnchorFree.reflect`). -/
theorem pairChange_admissible {σ : SymbolField} {V : Cell → Bool} {p : LatticeHalfEdge} (hρ : ReflInvariant σ)
    (hV : VisitedReflInvariant V) (hK : StageAnchorFree σ V p) : AdmissibleChange σ V (pairChange σ p) :=
  AdmissibleChange.add (memInd_admissible hK) (memInd_admissible (StageAnchorFree.reflect hρ hV hK))

section Distinct
variable {σ : SymbolField} {p : LatticeHalfEdge}

/-- Under distinctness, the paired change is 1 on the component of p (the other indicator vanishes there). -/
theorem pairChange_of_connected (hd : ¬ (tiling σ).CurveConnected p (reflectHalfEdge p)) {q : LatticeHalfEdge}
    (hq : (tiling σ).CurveConnected p q) : pairChange σ p q = 1 := by
  have h2 : ¬ (tiling σ).CurveConnected (reflectHalfEdge p) q := fun h =>
    hd ((tiling σ).curveGraph.connected_trans hq ((tiling σ).curveGraph.connected_symm h))
  show memInd σ p q + memInd σ (reflectHalfEdge p) q = 1
  rw [memInd_of σ p q hq, memInd_of_not σ _ q h2, parity_add_zero]

/-- Under distinctness, the paired change is 1 on the mirror component. -/
theorem pairChange_of_connected_reflect (hd : ¬ (tiling σ).CurveConnected p (reflectHalfEdge p))
    {q : LatticeHalfEdge} (hq : (tiling σ).CurveConnected (reflectHalfEdge p) q) : pairChange σ p q = 1 := by
  have h1 : ¬ (tiling σ).CurveConnected p q := fun h =>
    hd ((tiling σ).curveGraph.connected_trans h ((tiling σ).curveGraph.connected_symm hq))
  show memInd σ p q + memInd σ (reflectHalfEdge p) q = 1
  rw [memInd_of_not σ p q h1, memInd_of σ _ q hq, parity_zero_add]

/-- Under distinctness, the paired change is 1 at p. -/
theorem pairChange_self (hd : ¬ (tiling σ).CurveConnected p (reflectHalfEdge p)) : pairChange σ p p = 1 :=
  pairChange_of_connected hd (.refl _)

/-- Under distinctness, the paired change is 1 at the raw image of p. -/
theorem pairChange_reflect_self (hd : ¬ (tiling σ).CurveConnected p (reflectHalfEdge p)) :
    pairChange σ p (reflectHalfEdge p) = 1 :=
  pairChange_of_connected_reflect hd (.refl _)

end Distinct

/-- Off the union of the two components the paired change is 0 (no distinctness needed). -/
theorem pairChange_off {σ : SymbolField} {p q : LatticeHalfEdge} (h1 : ¬ (tiling σ).CurveConnected p q)
    (h2 : ¬ (tiling σ).CurveConnected (reflectHalfEdge p) q) : pairChange σ p q = 0 := by
  show memInd σ p q + memInd σ (reflectHalfEdge p) q = 0
  rw [memInd_of_not σ p q h1, memInd_of_not σ _ q h2, parity_add_zero]

/-- **The self-mirror case**: if p's component contains its raw image, the two indicators coincide and their sum
vanishes everywhere — adding an indicator to itself cancels. This is NOT a label flip. -/
theorem pairChange_self_mirror {σ : SymbolField} {p : LatticeHalfEdge}
    (hc : (tiling σ).CurveConnected p (reflectHalfEdge p)) (q : LatticeHalfEdge) : pairChange σ p q = 0 := by
  have h : memInd σ (reflectHalfEdge p) q = memInd σ p q := by
    by_cases hq : (tiling σ).CurveConnected p q
    · rw [memInd_of σ p q hq,
        memInd_of σ _ q ((tiling σ).curveGraph.connected_trans ((tiling σ).curveGraph.connected_symm hc) hq)]
    · have hq' : ¬ (tiling σ).CurveConnected (reflectHalfEdge p) q := fun h' =>
        hq ((tiling σ).curveGraph.connected_trans hc h')
      rw [memInd_of_not σ p q hq, memInd_of_not σ _ q hq']
  show memInd σ p q + memInd σ (reflectHalfEdge p) q = 0
  rw [h, parity_double]

/-- In the self-mirror case the paired change produces σ itself (the zero change): no alternative arises. -/
theorem changedField_pairChange_self_mirror {σ : SymbolField} {p : LatticeHalfEdge}
    (hc : (tiling σ).CurveConnected p (reflectHalfEdge p)) : changedField σ (pairChange σ p) = σ := by
  have h : pairChange σ p = fun _ => 0 := funext (pairChange_self_mirror hc)
  rw [h, changedField_zero]

/-! ## The symmetric certified alternative -/

/-- **The symmetric certified alternative** (arbitrary origin label o). Hypotheses: `hρ : ReflInvariant σ`,
`hV : VisitedReflInvariant V`, a certificate C of (σ, V, o), `hK : StageAnchorFree σ V p` and distinctness
`hd : ¬ (tiling σ).CurveConnected p (reflectHalfEdge p)`. The changed field `changedField σ (pairChange σ p)` is
reflection-invariant (the criterion), has the full rotor field, the tiling and the complete stored stage record of σ,
carries a certificate with the SAME visited set V (by construction) and origin label o whose label at every
half-edge is C.τ q + pairChange σ p q — flipped on both members of the pair, unchanged off their union — and differs
from σ (`changedField_injective` against the zero change). A certificate-level alternative, not a return. -/
theorem symmetric_alternative {σ : SymbolField} {V : Cell → Bool} {o : Parity} {p : LatticeHalfEdge}
    (hρ : ReflInvariant σ) (hV : VisitedReflInvariant V) (C : Certificate σ V o) (hK : StageAnchorFree σ V p)
    (hd : ¬ (tiling σ).CurveConnected p (reflectHalfEdge p)) :
    ReflInvariant (changedField σ (pairChange σ p)) ∧
      (∀ x, rotorOf (changedField σ (pairChange σ p) x) = rotorOf (σ x)) ∧
      tiling (changedField σ (pairChange σ p)) = tiling σ ∧
      stageRecord (changedField σ (pairChange σ p)) V = stageRecord σ V ∧
      (∃ C' : Certificate (changedField σ (pairChange σ p)) V o,
        (∀ q, C'.τ q = C.τ q + pairChange σ p q) ∧ C'.τ p = C.τ p + 1 ∧
          C'.τ (reflectHalfEdge p) = C.τ (reflectHalfEdge p) + 1 ∧
          ∀ q, ¬ (tiling σ).CurveConnected p q → ¬ (tiling σ).CurveConnected (reflectHalfEdge p) q →
            C'.τ q = C.τ q) ∧
      changedField σ (pairChange σ p) ≠ σ := by
  have hδ := pairChange_admissible hρ hV hK
  obtain ⟨hrot, htil, hrec, C', hC'⟩ := simultaneous_change σ V o C (pairChange σ p) hδ
  refine ⟨(reflInvariant_changedField_iff hρ C hδ).mpr (pairChange_reflect hρ p), hrot, htil, hrec,
    ⟨C', hC', ?_, ?_, ?_⟩, ?_⟩
  · rw [hC' p, pairChange_self hd]
  · rw [hC' (reflectHalfEdge p), pairChange_reflect_self hd]
  · intro q h1 h2
    rw [hC' q, pairChange_off h1 h2, parity_add_zero]
  · intro heq
    have hz := changedField_injective C hδ (admissible_zero σ V) (heq.trans (changedField_zero σ).symm)
    have h1 : pairChange σ p p = 1 := pairChange_self hd
    have h2 : pairChange σ p p = 0 := congrFun hz p
    rw [h2] at h1
    exact absurd h1 (by decide)

/-! ## Components avoiding the mirror line -/

/-- **For a component avoiding the mirror line, the paired change vanishes on every component meeting the line**:
neither member of the pair meets it (`meetsLine_iff_of_connected`, `meetsLine_reflect`). -/
theorem pairChange_zero_of_meetsLine {σ : SymbolField} {p : LatticeHalfEdge} (hρ : ReflInvariant σ)
    (hm : ¬ MeetsLine (tiling σ) p) (q : LatticeHalfEdge) (hq : MeetsLine (tiling σ) q) : pairChange σ p q = 0 := by
  apply pairChange_off
  · intro h
    exact hm ((meetsLine_iff_of_connected (tiling σ) h).mpr hq)
  · intro h
    exact hm ((meetsLine_reflect hρ p).mp ((meetsLine_iff_of_connected (tiling σ) h).mpr hq))

/-- The changed certificate of the paired change keeps C's labels on every component meeting the line. -/
theorem symmetric_alternative_labels_on_line {σ : SymbolField} {V : Cell → Bool} {o : Parity} {p : LatticeHalfEdge}
    (hρ : ReflInvariant σ) (hV : VisitedReflInvariant V) (C : Certificate σ V o) (hK : StageAnchorFree σ V p)
    (hm : ¬ MeetsLine (tiling σ) p) (q : LatticeHalfEdge) (hq : MeetsLine (tiling σ) q) :
    (changedCertificate C (pairChange_admissible hρ hV hK)).τ q = C.τ q := by
  rw [changedCertificate_τ, pairChange_zero_of_meetsLine hρ hm q hq, parity_add_zero]

/-- **The symmetric certified alternative of a component avoiding the mirror line**: distinctness is derived
(`not_connected_reflect_of_not_meetsLine`), and the labels are preserved on every component meeting the line. -/
theorem symmetric_alternative_of_not_meetsLine {σ : SymbolField} {V : Cell → Bool} {o : Parity}
    {p : LatticeHalfEdge} (hρ : ReflInvariant σ) (hV : VisitedReflInvariant V) (C : Certificate σ V o)
    (hK : StageAnchorFree σ V p) (hm : ¬ MeetsLine (tiling σ) p) :
    ReflInvariant (changedField σ (pairChange σ p)) ∧
      (∀ x, rotorOf (changedField σ (pairChange σ p) x) = rotorOf (σ x)) ∧
      tiling (changedField σ (pairChange σ p)) = tiling σ ∧
      stageRecord (changedField σ (pairChange σ p)) V = stageRecord σ V ∧
      (∃ C' : Certificate (changedField σ (pairChange σ p)) V o,
        (∀ q, C'.τ q = C.τ q + pairChange σ p q) ∧ C'.τ p = C.τ p + 1 ∧
          C'.τ (reflectHalfEdge p) = C.τ (reflectHalfEdge p) + 1 ∧
          (∀ q, ¬ (tiling σ).CurveConnected p q → ¬ (tiling σ).CurveConnected (reflectHalfEdge p) q →
            C'.τ q = C.τ q) ∧
          ∀ q, MeetsLine (tiling σ) q → C'.τ q = C.τ q) ∧
      changedField σ (pairChange σ p) ≠ σ := by
  obtain ⟨h1, h2, h3, h4, ⟨C', hC', h5, h6, h7⟩, h8⟩ :=
    symmetric_alternative hρ hV C hK (not_connected_reflect_of_not_meetsLine (tiling σ) p hm)
  refine ⟨h1, h2, h3, h4, ⟨C', hC', h5, h6, h7, fun q hq => ?_⟩, h8⟩
  rw [hC' q, pairChange_zero_of_meetsLine hρ hm q hq, parity_add_zero]

/-! ## The exclusion by symmetry -/

/-- **The single-component twin of a component distinct from its mirror is not reflection-invariant**: by the
criterion (→, with the base certificate C), invariance would force `memInd σ p (reflectHalfEdge p) = memInd σ p p`,
i.e. 0 = 1. An exclusion by symmetry; NOT a classification of reachable states, nothing about returns. -/
theorem toggleComponent_not_reflInvariant {σ : SymbolField} {V : Cell → Bool} {o : Parity} {p : LatticeHalfEdge}
    (hρ : ReflInvariant σ) (C : Certificate σ V o) (hK : StageAnchorFree σ V p)
    (hd : ¬ (tiling σ).CurveConnected p (reflectHalfEdge p)) : ¬ ReflInvariant (toggleComponent σ p) := by
  rw [← changedField_memInd]
  intro h
  have h1 := (reflInvariant_changedField_iff hρ C (memInd_admissible hK)).mp h p
  rw [memInd_of_not σ p _ hd, memInd_of σ p p (.refl _)] at h1
  exact absurd h1 (by decide)

/-- The exclusion for a component avoiding the mirror line (distinctness derived). -/
theorem toggleComponent_not_reflInvariant_of_not_meetsLine {σ : SymbolField} {V : Cell → Bool} {o : Parity}
    {p : LatticeHalfEdge} (hρ : ReflInvariant σ) (C : Certificate σ V o) (hK : StageAnchorFree σ V p)
    (hm : ¬ MeetsLine (tiling σ) p) : ¬ ReflInvariant (toggleComponent σ p) :=
  toggleComponent_not_reflInvariant hρ C hK (not_connected_reflect_of_not_meetsLine (tiling σ) p hm)

end TurmiteLean.Parity
