import TurmiteLean.Parity.VectorInterfaceD
import TurmiteLean.Parity.ReflectionVector

/-!
# Recognising mirror relationships between scheduled requests from recorded finite data

The D-aware schedule `scheduleD` carries, for every request, its entry representative and the closed path
the trace recorded. This module proves the schedule-level facts those requests satisfy at an actual return
(`scheduleD_request_facts`: the entry is an entry representative on its own path, and the path is EXACTLY
the entry representatives of the entry's component — coverage; `scheduleD_connected_eq`: two scheduled
requests on one component are one request; `scheduleD_pos_distinct`: distinct positions are on distinct
components), and establishes the finite recognition test.

**The recognition test** is `MirrorTest r r' := reflectEntry r.entry ∈ r'.path` — whether the
ENTRY-PRESERVING reflected representative of r's entry (`reflectEntry p = cross (reflectHalfEdge p)`) lies
on r'’s saved closed path. It reads two recorded fields and asks no oracle. Its exact correspondence
(`scheduleD_mirrorTest_iff`): at an actual return with a correct rotor oracle, the test holds iff
`reflectEntry r.entry` lies on r'’s component — reflected-component membership. No reflection invariance is
needed for that correspondence; it is needed for the meaning "r'’s component is the mirror image of r’s"
and for the equivalence structure. The RAW image `reflectHalfEdge r.entry` is an exit half-edge and never
lies on a saved path (`scheduleD_raw_image_not_mem`): raw reflection, entry-preserving reflection and the
reflected local arc are kept apart, and nothing assumes the directed paths are reflected in the same order.

**The semantic orbit relation** `SameOrbit T e e'` — the components of e and e' are equal or mirror
images (e' lies on the component of e or of `reflectEntry e`) — is an equivalence relation on half-edges
when the tiling is reflection-symmetric (`sameOrbit_refl`, `sameOrbit_symm`, `sameOrbit_trans`, from
`connected_reflectEntry` and the involutivity of `reflectEntry`); the stage symmetry comes from the existing
preservation theorem `lapIter_reflect`. **The operational orbit relation** `OrbitRelated r r'` — equal
requests, or the mirror test in either direction — coincides with it on scheduled requests
(`scheduleD_orbitRelated_iff`: the direction from the test to the semantics needs reflection invariance for
the reversed test; the direction from the semantics to the test needs only the actual geometry).
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Schedule-level facts -/

section Facts
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Every scheduled request** at an actual return with a correct rotor oracle: its entry is an entry
representative lying on its own recorded path, and its path is exactly the set of entry representatives of
its entry's component (membership ⇔ entry status and connectedness — coverage and path-on-curve). -/
theorem scheduleD_request_facts (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) (req : ParityRequest)
    (hreq : req ∈ scheduleD R o ov items) :
    TruchetOrientation.isEntry req.entry = true ∧ req.entry ∈ req.path ∧
    ∀ k, k ∈ req.path ↔
      (TruchetOrientation.isEntry k = true ∧ (tiling (lapIter i σ₀)).CurveConnected req.entry k) := by
  have hreq' : req ∈ ReceiptDX.requests (foldDXFromEmpty R o ov dummyAnswer items).1 := hreq
  obtain ⟨rc, hrc, v, hin⟩ := (mem_requestsD_iff _ req).mp hreq'
  have hexec := receiptDX_exec R o ov dummyAnswer items CurveCache.empty rc hrc
  rw [hexec] at hin
  obtain ⟨hc, he, hp, _⟩ := traceDX_input_some R o ov dummyAnswer rc.ctx rc.cacheBefore rc.fuel req v hin
  have hns : (tiling (lapIter i σ₀)).CurveConnected rc.ctx.start (normalise R o rc.ctx.start) :=
    normalise_connected_actual hR hb o ho rc.ctx.start
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact normalise_entry R o rc.ctx.start
  · rw [he, hp]
    exact List.mem_of_getLast? (traceD_path_getLastOpt R o ov rc.ctx rc.cacheBefore rc.fuel)
  · intro k
    rw [hp, he]
    constructor
    · intro hk
      obtain ⟨hconn, hent⟩ := traceD_path_on_curve hR hb o ho ov rc.ctx rc.cacheBefore rc.fuel k hk
      exact ⟨hent, (tiling (lapIter i σ₀)).curveGraph.connected_trans
        ((tiling (lapIter i σ₀)).curveGraph.connected_symm hns) hconn⟩
    · rintro ⟨hent, hconn⟩
      exact traceD_closed_path_covers hR hb o ho ov rc.ctx rc.cacheBefore rc.fuel hc k hent
        ((tiling (lapIter i σ₀)).curveGraph.connected_trans hns hconn)

/-- The entry of a scheduled request is an entry representative. -/
theorem scheduleD_entry_isEntry (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) (req : ParityRequest)
    (hreq : req ∈ scheduleD R o ov items) : TruchetOrientation.isEntry req.entry = true :=
  (scheduleD_request_facts hR hb o ho ov items req hreq).1

/-- Path membership of a scheduled request is membership of its entry's component among entry
representatives. -/
theorem scheduleD_path_mem_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) (req : ParityRequest)
    (hreq : req ∈ scheduleD R o ov items) (k : LatticeHalfEdge) :
    k ∈ req.path ↔ (TruchetOrientation.isEntry k = true ∧ (tiling (lapIter i σ₀)).CurveConnected req.entry k) :=
  (scheduleD_request_facts hR hb o ho ov items req hreq).2.2 k

/-- **Two scheduled requests on one component are one request** (from the completed distinct-component
result of the D-aware fold; no answer correctness enters). -/
theorem scheduleD_connected_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (r r' : ParityRequest) (hr : r ∈ scheduleD R o ov items) (hr' : r' ∈ scheduleD R o ov items)
    (h : (tiling (lapIter i σ₀)).CurveConnected r.entry r'.entry) : r = r' := by
  have hr₁ : r ∈ ReceiptDX.requests (foldDXFromEmpty R o ov dummyAnswer items).1 := hr
  have hr₂ : r' ∈ ReceiptDX.requests (foldDXFromEmpty R o ov dummyAnswer items).1 := hr'
  obtain ⟨rc, hrc, v, hin⟩ := (mem_requestsD_iff _ r).mp hr₁
  obtain ⟨rc', hrc', v', hin'⟩ := (mem_requestsD_iff _ r').mp hr₂
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hrc
  obtain ⟨p', hp'⟩ := List.getElem?_of_mem hrc'
  rcases Nat.lt_trichotomy p p' with hlt | heq | hgt
  · exact absurd h (foldDX_requests_distinct hR hb o ho ov dummyAnswer items CurveCache.empty p p' hlt rc rc'
      hp hp' r r' v v' hin hin')
  · subst heq
    rw [hp] at hp'
    have hrr : rc = rc' := Option.some.inj hp'
    subst hrr
    rw [hin] at hin'
    exact (Prod.mk.inj (Option.some.inj hin')).1
  · exact absurd ((tiling (lapIter i σ₀)).curveGraph.connected_symm h)
      (foldDX_requests_distinct hR hb o ho ov dummyAnswer items CurveCache.empty p' p hgt rc' rc hp' hp
        r' r v' v hin' hin)

/-- **Distinct schedule positions are on distinct components.** -/
theorem scheduleD_pos_distinct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) (a b : Nat)
    (ha : a < (scheduleD R o ov items).length) (hbn : b < (scheduleD R o ov items).length) (hab : a ≠ b) :
    ¬ (tiling (lapIter i σ₀)).CurveConnected ((scheduleD R o ov items)[a]).entry
      ((scheduleD R o ov items)[b]).entry := by
  intro h
  have heq := scheduleD_connected_eq hR hb o ho ov items _ _ (List.getElem_mem ha) (List.getElem_mem hbn) h
  exact hab (scheduleD_posInjective hR hb o ho ov items a b ha hbn heq)

end Facts

/-! ## The recognition test -/

/-- **The finite mirror test**: the entry-preserving reflected representative of r's entry lies on r'’s saved
closed path. Two recorded fields; no oracle. -/
def MirrorTest (r r' : ParityRequest) : Prop := reflectEntry r.entry ∈ r'.path

/-- **The semantic orbit relation**: e' lies on the component of e or on the component of the
entry-preserving image of e — the components are equal or mirror images. -/
def SameOrbit (T : Configuration) (e e' : LatticeHalfEdge) : Prop :=
  T.CurveConnected e e' ∨ T.CurveConnected (reflectEntry e) e'

/-- **The operational orbit relation** on requests: equal, or the mirror test in either direction. -/
def OrbitRelated (r r' : ParityRequest) : Prop := r = r' ∨ MirrorTest r r' ∨ MirrorTest r' r

theorem orbitRelated_refl (r : ParityRequest) : OrbitRelated r r := Or.inl rfl

theorem orbitRelated_symm {r r' : ParityRequest} (h : OrbitRelated r r') : OrbitRelated r' r := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

section Recognition
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Recognition.** At an actual return with a correct rotor oracle, the mirror test between two scheduled
requests holds exactly when the entry-preserving image of r's entry lies on r'’s component. No reflection
invariance is needed for this correspondence. -/
theorem scheduleD_mirrorTest_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (r r' : ParityRequest) (hr : r ∈ scheduleD R o ov items) (hr' : r' ∈ scheduleD R o ov items) :
    MirrorTest r r' ↔ (tiling (lapIter i σ₀)).CurveConnected (reflectEntry r.entry) r'.entry := by
  have hent := scheduleD_entry_isEntry hR hb o ho ov items r hr
  unfold MirrorTest
  rw [scheduleD_path_mem_iff hR hb o ho ov items r' hr']
  constructor
  · rintro ⟨_, hconn⟩
    exact (tiling (lapIter i σ₀)).curveGraph.connected_symm hconn
  · intro hconn
    refine ⟨?_, (tiling (lapIter i σ₀)).curveGraph.connected_symm hconn⟩
    rw [isEntry_reflectEntry]
    exact hent

/-- The RAW reflected half-edge is an exit half-edge and never lies on a saved closed path: the test must use
the entry-preserving representative. -/
theorem scheduleD_raw_image_not_mem (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (r r' : ParityRequest) (hr : r ∈ scheduleD R o ov items) (hr' : r' ∈ scheduleD R o ov items) :
    reflectHalfEdge r.entry ∉ r'.path := by
  intro hmem
  have hent := scheduleD_entry_isEntry hR hb o ho ov items r hr
  have h := ((scheduleD_path_mem_iff hR hb o ho ov items r' hr' _).mp hmem).1
  rw [isEntry_reflect, hent] at h
  exact absurd h (by decide)

end Recognition

/-! ## The semantic orbit relation is an equivalence under reflection symmetry -/

section Equivalence
variable {σ : SymbolField}

theorem sameOrbit_refl (e : LatticeHalfEdge) : SameOrbit (tiling σ) e e :=
  Or.inl ((tiling σ).curveGraph.connected_power _ 0)

theorem sameOrbit_symm (hρ : ReflInvariant σ) {e e' : LatticeHalfEdge} (h : SameOrbit (tiling σ) e e') :
    SameOrbit (tiling σ) e' e := by
  rcases h with h | h
  · exact Or.inl ((tiling σ).curveGraph.connected_symm h)
  · have h2 := connected_reflectEntry hρ h
    rw [reflectEntry_involutive] at h2
    exact Or.inr ((tiling σ).curveGraph.connected_symm h2)

theorem sameOrbit_trans (hρ : ReflInvariant σ) {e e' e'' : LatticeHalfEdge} (h1 : SameOrbit (tiling σ) e e')
    (h2 : SameOrbit (tiling σ) e' e'') : SameOrbit (tiling σ) e e'' := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl ((tiling σ).curveGraph.connected_trans h1 h2)
  · exact Or.inr ((tiling σ).curveGraph.connected_trans (connected_reflectEntry hρ h1) h2)
  · exact Or.inr ((tiling σ).curveGraph.connected_trans h1 h2)
  · have h3 := connected_reflectEntry hρ h1
    rw [reflectEntry_involutive] at h3
    exact Or.inl ((tiling σ).curveGraph.connected_trans h3 h2)

end Equivalence

/-! ## The operational relation coincides with the semantic one on the schedule -/

section Coincidence
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- From the semantics to the test: no reflection invariance is needed. -/
theorem scheduleD_orbitRelated_of_sameOrbit (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (r r' : ParityRequest) (hr : r ∈ scheduleD R o ov items) (hr' : r' ∈ scheduleD R o ov items)
    (h : SameOrbit (tiling (lapIter i σ₀)) r.entry r'.entry) : OrbitRelated r r' := by
  rcases h with h | h
  · exact Or.inl (scheduleD_connected_eq hR hb o ho ov items r r' hr hr' h)
  · exact Or.inr (Or.inl ((scheduleD_mirrorTest_iff hR hb o ho ov items r r' hr hr').mpr h))

/-- From the test to the semantics: the reversed test is transported through the stage's reflection
symmetry, derived from the preservation theorem `lapIter_reflect`. -/
theorem scheduleD_sameOrbit_of_orbitRelated (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (r r' : ParityRequest) (hr : r ∈ scheduleD R o ov items) (hr' : r' ∈ scheduleD R o ov items)
    (h : OrbitRelated r r') : SameOrbit (tiling (lapIter i σ₀)) r.entry r'.entry := by
  have hT : ReflInvariant (lapIter i σ₀) := lapIter_reflect i σ₀ hρ
  rcases h with h | h | h
  · rw [h]
    exact sameOrbit_refl _
  · exact Or.inr ((scheduleD_mirrorTest_iff hR hb o ho ov items r r' hr hr').mp h)
  · have h1 := (scheduleD_mirrorTest_iff hR hb o ho ov items r' r hr' hr).mp h
    exact sameOrbit_symm hT (Or.inr h1)

/-- **Coincidence**: on scheduled requests the operational orbit relation is the semantic one. -/
theorem scheduleD_orbitRelated_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (r r' : ParityRequest) (hr : r ∈ scheduleD R o ov items) (hr' : r' ∈ scheduleD R o ov items) :
    OrbitRelated r r' ↔ SameOrbit (tiling (lapIter i σ₀)) r.entry r'.entry :=
  ⟨scheduleD_sameOrbit_of_orbitRelated hR hb hρ o ho ov items r r' hr hr',
    scheduleD_orbitRelated_of_sameOrbit hR hb o ho ov items r r' hr hr'⟩

end Coincidence

end TurmiteLean.Parity
