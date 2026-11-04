import TurmiteLean.Parity.AdmissibleChange
import TurmiteLean.Parity.Anchors

/-!
# The converse at origin label 1: classification of certified alternatives

Fix a certificate `C : Certificate σ V 1` and an alternative field σ' with a certificate `C' : Certificate σ' V 1`
for the SAME visited set V and the SAME origin label 1, with equal FULL rotor fields
(`hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)`) and equal complete stored stage records
(`hrec : stageRecord σ V = stageRecord σ' V`). Put δ q := C.τ q + C'.τ q.

* **The extraction.** The rotor fields give the tiling (`tiling_eq_of_rotor`), hence `OnGamma`, `visitCount` and
  `GammaCell`; the record's F0 field gives `Exchanged σ' = Exchanged σ` (`exchanged_eq_of_record`), hence the
  tiling of the lapped field (`tiling_lap_eq_of`), `AttachedAt`, `OnCompanion` and `CompanionCell`; its F1 field
  gives `Exchanged (lapSymbols σ') = Exchanged (lapSymbols σ)` (`exchanged_lap_eq_of_record`), hence the companions
  of the second lap. The dependent π field is handled explicitly: `StoredArcState.π_congr` compares π at one cell
  of the domain with a membership proof taken in each record, `stageRecord_piDom_of` (the converse of the reviewed
  `stageRecord_piDom`) gives membership from the stage facts, and `parity_eq_on_piDom` reads the equal parities.
* **The zero conditions, from the existing certificate-level anchors** (`Anchors.lean`, all at origin label 1),
  applied to C and to C' and compared through the equal stored fields: on a cell of `GammaCell σ`,
  `Certificate.gamma_label` or `Certificate.anchor_gamma` (B1, with F0) — `delta_zero_gamma`; on a cell of
  `GammaCell (lapSymbols σ)` off it, `Certificate.anchor_next_gamma_arc` or `Certificate.anchor_next_gamma_other`
  (B2, with F1) — `delta_zero_next_gamma_off`, combined in `delta_zero_next_gamma`; on a cell of
  `CompanionCell (lapSymbols σ)` off both, `Certificate.anchor_fossil_arc` or `Certificate.anchor_fossil_other`
  (B3, with π) — `delta_zero_fossil_off`, combined in `delta_zero_companion`; on an unvisited cell both
  certificates vanish. No anchor agreement, realisation premise or reconstruction is assumed.
* **The converse.** δ is admissible (`delta_admissible`); σ' is exactly the field constructed from σ and δ
  (`converse_field`) and C'.τ is exactly the constructed labels (`converse_labels`); `classification_converse`
  bundles the three at origin label 1. The field and label identities alone need only the two cell equations and the
  equal rotor fields (any visited sets, any origin labels); the record, the shared visited set and the origin label
  1 enter through admissibility.
* **The classification** (`classification_iff`, origin label 1): σ' carries a certificate with the visited set V and
  origin label 1, the full rotor field of σ and the stored record of σ exactly when σ' = `changedField σ δ` for an
  admissible δ — the backward direction is `simultaneous_change` (which holds for every origin label). With
  `changedField_injective` and `changedCertificate_unique` the correspondence is one-to-one and determines the labels.

Scope. A classification of same-record, same-full-rotor, same-visited CERTIFIED alternatives: full rotor equality is
assumed, never agreement on a restricted query footprint; the origin-label-1 restriction is where the anchor theorems
live. It is not a classification of reachable states, of returns of any start, or of the complete operational input
equivalence relation; nothing here asserts that an alternative occurs on R or supplies an operational recovery
procedure.
-/

namespace TurmiteLean.Parity

/-! ## Symbol and parity identities (finite tables) -/

/-- A symbol is determined by its rotor and its parity (a sixteen-case table). -/
theorem symbol_eq_of_rotor_parity (a b : Symbol) (hr : rotorOf a = rotorOf b) (hp : parity a = parity b) :
    a = b := by
  revert a b; decide

/-- Same rotor and complemented parity: the other symbol is `flip0` of the first (a sixteen-case table). -/
theorem eq_flip0_of_rotor_parity (a b : Symbol) (hr : rotorOf a = rotorOf b) (hp : parity b = parity a + 1) :
    b = flip0 a := by
  revert a b; decide

/-- The cell identity of the converse: c + d = (a + b) + ((a + c) + (b + d)) (a sixteen-case table). -/
theorem parity_cell_sum (a b c d : Parity) : c + d = a + b + ((a + c) + (b + d)) := by
  revert a b c d; decide

/-- b = a + (a + b) (a four-case table). -/
theorem parity_add_cancel_left (a b : Parity) : b = a + (a + b) := by
  revert a b; decide

open Classical

/-! ## Extraction: the stage data shared by the two fields -/

section Extraction
variable {σ σ' : SymbolField}

/-- Equal full rotor fields give equal tilings. -/
theorem tiling_eq_of_rotor (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)) : tiling σ' = tiling σ := by
  show rotorConfiguration (fun c => rotorOf (σ' c)) = rotorConfiguration (fun c => rotorOf (σ c))
  exact congrArg rotorConfiguration (funext hrot)

theorem onGamma_eq_of_tiling (h : tiling σ' = tiling σ) : OnGamma σ' = OnGamma σ := by
  show (fun q => (tiling σ').CurveConnected axisEdge q) = (fun q => (tiling σ).CurveConnected axisEdge q)
  rw [h]

theorem visitCount_eq_of_tiling (h : tiling σ' = tiling σ) : visitCount σ' = visitCount σ := by
  have hg : gammaIndicator σ' = gammaIndicator σ := by
    show (fun q => if OnGamma σ' q then 1 else 0) = (fun q => if OnGamma σ q then 1 else 0)
    rw [onGamma_eq_of_tiling h]
  show (fun x => gammaIndicator σ' ⟨x, (entryPair (oddColour x)).1⟩ +
      gammaIndicator σ' ⟨x, (entryPair (oddColour x)).2⟩) =
    (fun x => gammaIndicator σ ⟨x, (entryPair (oddColour x)).1⟩ + gammaIndicator σ ⟨x, (entryPair (oddColour x)).2⟩)
  rw [hg]

theorem gammaCell_eq_of_tiling (h : tiling σ' = tiling σ) : GammaCell σ' = GammaCell σ := by
  show (fun x => ∃ s, OnGamma σ' ⟨x, s⟩) = (fun x => ∃ s, OnGamma σ ⟨x, s⟩)
  rw [onGamma_eq_of_tiling h]

/-- Attachment sites read the tiling, the visit counts and the exchange set. -/
theorem attachedAt_eq_of (h : tiling σ' = tiling σ) (hE : Exchanged σ' = Exchanged σ) :
    AttachedAt σ' = AttachedAt σ := by
  show (fun x u => visitCount σ' x = 1 ∧ Exchanged σ' x ∧ ¬ OnGamma σ' ⟨x, u⟩) =
    (fun x u => visitCount σ x = 1 ∧ Exchanged σ x ∧ ¬ OnGamma σ ⟨x, u⟩)
  rw [visitCount_eq_of_tiling h, hE, onGamma_eq_of_tiling h]

theorem onCompanion_eq_of (h : tiling σ' = tiling σ) (hE : Exchanged σ' = Exchanged σ) :
    OnCompanion σ' = OnCompanion σ := by
  show (fun q => ∃ x u, AttachedAt σ' x u ∧ (tiling σ').CurveConnected ⟨x, u⟩ q) =
    (fun q => ∃ x u, AttachedAt σ x u ∧ (tiling σ).CurveConnected ⟨x, u⟩ q)
  rw [attachedAt_eq_of h hE, h]

theorem companionCell_eq_of (h : tiling σ' = tiling σ) (hE : Exchanged σ' = Exchanged σ) :
    CompanionCell σ' = CompanionCell σ := by
  show (fun x => ∃ s, OnCompanion σ' ⟨x, s⟩) = (fun x => ∃ s, OnCompanion σ ⟨x, s⟩)
  rw [onCompanion_eq_of h hE]

/-- The lapped tiling is the tiling with the exchanged tiles switched (`tiling_lap`): equal for the two fields. -/
theorem tiling_lap_eq_of (h : tiling σ' = tiling σ) (hE : Exchanged σ' = Exchanged σ) :
    tiling (lapSymbols σ') = tiling (lapSymbols σ) := by
  funext x
  rw [tiling_lap, tiling_lap, hE, h]

/-- The record's F0 field: the exchange sets of the first lap agree. -/
theorem exchanged_eq_of_record {V : Cell → Bool} (hrec : stageRecord σ V = stageRecord σ' V) :
    Exchanged σ' = Exchanged σ :=
  (congrArg StoredArcState.F0 hrec).symm

/-- The record's F1 field: the exchange sets of the second lap agree. -/
theorem exchanged_lap_eq_of_record {V : Cell → Bool} (hrec : stageRecord σ V = stageRecord σ' V) :
    Exchanged (lapSymbols σ') = Exchanged (lapSymbols σ) :=
  (congrArg StoredArcState.F1 hrec).symm

end Extraction

/-! ## The dependent π field -/

/-- **π across an equality of records, with its dependent domain explicit.** For equal records, π takes the same
value at a cell of the Π domain, the membership proof being taken in each record separately. -/
theorem StoredArcState.π_congr {R R' : StoredArcState} (h : R = R') (x : Cell)
    (hx : ObsPi (arcHalfEdges R.arcs0) (arcHalfEdges R.arcs1) (arcHalfEdges R.arcsFos) x)
    (hx' : ObsPi (arcHalfEdges R'.arcs0) (arcHalfEdges R'.arcs1) (arcHalfEdges R'.arcsFos) x) :
    R.π ⟨x, hx⟩ = R'.π ⟨x, hx'⟩ := by
  subst h
  rfl

/-- **Membership of the Π domain** (the converse of the reviewed `stageRecord_piDom`): a companion cell of the lap of
`lapSymbols σ` off both origin curves is a cell of the record's Π domain (through `arcHalfEdges_arcsOf`). -/
theorem stageRecord_piDom_of (σ : SymbolField) (V : Cell → Bool) (x : Cell) (hf : CompanionCell (lapSymbols σ) x)
    (h0 : ¬ GammaCell σ x) (h1 : ¬ GammaCell (lapSymbols σ) x) : (stageRecord σ V).erase.PiDom x := by
  obtain ⟨s, hs⟩ := hf
  show ArcCells (arcHalfEdges (arcsOf (tiling (lapSymbols σ)) (OnCompanion (lapSymbols σ)))) x ∧
    ¬ ArcCells (arcHalfEdges (arcsOf (tiling σ) (OnGamma σ))) x ∧
    ¬ ArcCells (arcHalfEdges (arcsOf (tiling (lapSymbols σ)) (OnGamma (lapSymbols σ)))) x
  refine ⟨⟨s, (arcHalfEdges_arcsOf (tiling (lapSymbols σ)) (OnCompanion (lapSymbols σ))
    (onCompanion_mateClosed (lapSymbols σ)) ⟨x, s⟩).mpr hs⟩, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    exact h0 ⟨t, (arcHalfEdges_arcsOf (tiling σ) (OnGamma σ) (onGamma_mateClosed σ) ⟨x, t⟩).mp ht⟩
  · rintro ⟨t, ht⟩
    exact h1 ⟨t, (arcHalfEdges_arcsOf (tiling (lapSymbols σ)) (OnGamma (lapSymbols σ))
      (onGamma_mateClosed (lapSymbols σ)) ⟨x, t⟩).mp ht⟩

section Converse
variable {σ σ' : SymbolField} {V : Cell → Bool}

/-- **Equal parities on the Π domain, from the record's π field.** Both memberships are built from stage facts —
the σ'-side ones through the extracted equalities — and `StoredArcState.π_congr` compares π at the cell. -/
theorem parity_eq_on_piDom (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)) (hrec : stageRecord σ V = stageRecord σ' V)
    (x : Cell) (hf : CompanionCell (lapSymbols σ) x) (h0 : ¬ GammaCell σ x) (h1 : ¬ GammaCell (lapSymbols σ) x) :
    parity (σ x) = parity (σ' x) := by
  have htil := tiling_eq_of_rotor hrot
  have htil1 := tiling_lap_eq_of htil (exchanged_eq_of_record hrec)
  have hf' : CompanionCell (lapSymbols σ') x := by
    rw [companionCell_eq_of htil1 (exchanged_lap_eq_of_record hrec)]
    exact hf
  have h0' : ¬ GammaCell σ' x := by
    rw [gammaCell_eq_of_tiling htil]
    exact h0
  have h1' : ¬ GammaCell (lapSymbols σ') x := by
    rw [gammaCell_eq_of_tiling htil1]
    exact h1
  exact StoredArcState.π_congr hrec x (stageRecord_piDom_of σ V x hf h0 h1) (stageRecord_piDom_of σ' V x hf' h0' h1')

/-! ## The zero conditions, from the certificate-level anchors -/

/-- (B1) On a cell of the current origin curve the two labels agree at every side: 1 = 1 on Γ itself
(`gamma_label`), and the exchange indicator of the shared F0 off it (`anchor_gamma`). -/
theorem delta_zero_gamma (C : Certificate σ V 1) (C' : Certificate σ' V 1)
    (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)) (hrec : stageRecord σ V = stageRecord σ' V) (w : Cell)
    (hw : GammaCell σ w) (k : Side) : C.τ ⟨w, k⟩ + C'.τ ⟨w, k⟩ = 0 := by
  have htil := tiling_eq_of_rotor hrot
  by_cases hk : OnGamma σ ⟨w, k⟩
  · have hk' : OnGamma σ' ⟨w, k⟩ := by
      rw [onGamma_eq_of_tiling htil]
      exact hk
    rw [C.gamma_label hk, C'.gamma_label hk']
    decide
  · have hk' : ¬ OnGamma σ' ⟨w, k⟩ := by
      rw [onGamma_eq_of_tiling htil]
      exact hk
    have hw' : GammaCell σ' w := by
      rw [gammaCell_eq_of_tiling htil]
      exact hw
    rw [C.anchor_gamma w hw ⟨w, k⟩ hk k (.refl _), C'.anchor_gamma w hw' ⟨w, k⟩ hk' k (.refl _),
      exchanged_eq_of_record hrec]
    exact parity_double _

/-- (B2) On a cell of the next origin curve off the current one the two labels agree at every side: 0 on the next
origin curve (`anchor_next_gamma_arc`), and the exchange indicator of the shared F1 off it
(`anchor_next_gamma_other`). -/
theorem delta_zero_next_gamma_off (C : Certificate σ V 1) (C' : Certificate σ' V 1)
    (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)) (hrec : stageRecord σ V = stageRecord σ' V) (w : Cell)
    (hw : ¬ GammaCell σ w) (hw1 : GammaCell (lapSymbols σ) w) (k : Side) : C.τ ⟨w, k⟩ + C'.τ ⟨w, k⟩ = 0 := by
  have htil := tiling_eq_of_rotor hrot
  have htil1 := tiling_lap_eq_of htil (exchanged_eq_of_record hrec)
  have hw' : ¬ GammaCell σ' w := by
    rw [gammaCell_eq_of_tiling htil]
    exact hw
  by_cases hk1 : OnGamma (lapSymbols σ) ⟨w, k⟩
  · have hk1' : OnGamma (lapSymbols σ') ⟨w, k⟩ := by
      rw [onGamma_eq_of_tiling htil1]
      exact hk1
    rw [C.anchor_next_gamma_arc w hw ⟨w, k⟩ k (.refl _) hk1, C'.anchor_next_gamma_arc w hw' ⟨w, k⟩ k (.refl _) hk1',
      parity_add_zero]
  · have hw1' : GammaCell (lapSymbols σ') w := by
      rw [gammaCell_eq_of_tiling htil1]
      exact hw1
    have hk1' : ¬ OnGamma (lapSymbols σ') ⟨w, k⟩ := by
      rw [onGamma_eq_of_tiling htil1]
      exact hk1
    rw [C.anchor_next_gamma_other w hw hw1 ⟨w, k⟩ k (.refl _) hk1,
      C'.anchor_next_gamma_other w hw' hw1' ⟨w, k⟩ k (.refl _) hk1', exchanged_lap_eq_of_record hrec]
    exact parity_double _

/-- On every cell of the next origin curve the two labels agree at every side (B1 or B2). -/
theorem delta_zero_next_gamma (C : Certificate σ V 1) (C' : Certificate σ' V 1)
    (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)) (hrec : stageRecord σ V = stageRecord σ' V) (w : Cell)
    (hw1 : GammaCell (lapSymbols σ) w) (k : Side) : C.τ ⟨w, k⟩ + C'.τ ⟨w, k⟩ = 0 := by
  by_cases hw : GammaCell σ w
  · exact delta_zero_gamma C C' hrot hrec w hw k
  · exact delta_zero_next_gamma_off C C' hrot hrec w hw hw1 k

/-- (B3) On a companion cell of the lap of `lapSymbols σ` off both origin curves the two labels agree at every side:
1 on a fossil arc (`anchor_fossil_arc`), and the parity plus one off it (`anchor_fossil_other`), the parities being
equal by the record's π field (`parity_eq_on_piDom`). -/
theorem delta_zero_fossil_off (C : Certificate σ V 1) (C' : Certificate σ' V 1)
    (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)) (hrec : stageRecord σ V = stageRecord σ' V) (w : Cell)
    (hw : ¬ GammaCell σ w) (hw1 : ¬ GammaCell (lapSymbols σ) w) (hwf : CompanionCell (lapSymbols σ) w) (k : Side) :
    C.τ ⟨w, k⟩ + C'.τ ⟨w, k⟩ = 0 := by
  have htil := tiling_eq_of_rotor hrot
  have htil1 := tiling_lap_eq_of htil (exchanged_eq_of_record hrec)
  have hE1 := exchanged_lap_eq_of_record hrec
  have hw' : ¬ GammaCell σ' w := by
    rw [gammaCell_eq_of_tiling htil]
    exact hw
  by_cases hk1 : OnCompanion (lapSymbols σ) ⟨w, k⟩
  · have hk1' : OnCompanion (lapSymbols σ') ⟨w, k⟩ := by
      rw [onCompanion_eq_of htil1 hE1]
      exact hk1
    rw [C.anchor_fossil_arc w hw ⟨w, k⟩ k (.refl _) hk1, C'.anchor_fossil_arc w hw' ⟨w, k⟩ k (.refl _) hk1']
    decide
  · have hk1' : ¬ OnCompanion (lapSymbols σ') ⟨w, k⟩ := by
      rw [onCompanion_eq_of htil1 hE1]
      exact hk1
    have hwf' : CompanionCell (lapSymbols σ') w := by
      rw [companionCell_eq_of htil1 hE1]
      exact hwf
    rw [C.anchor_fossil_other w hw hwf ⟨w, k⟩ k (.refl _) hk1,
      C'.anchor_fossil_other w hw' hwf' ⟨w, k⟩ k (.refl _) hk1', parity_eq_on_piDom hrot hrec w hwf hw hw1]
    exact parity_double _

/-- On every companion cell of the lap of `lapSymbols σ` the two labels agree at every side (B1, B2 or B3). -/
theorem delta_zero_companion (C : Certificate σ V 1) (C' : Certificate σ' V 1)
    (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)) (hrec : stageRecord σ V = stageRecord σ' V) (w : Cell)
    (hwf : CompanionCell (lapSymbols σ) w) (k : Side) : C.τ ⟨w, k⟩ + C'.τ ⟨w, k⟩ = 0 := by
  by_cases hw : GammaCell σ w
  · exact delta_zero_gamma C C' hrot hrec w hw k
  · by_cases hw1 : GammaCell (lapSymbols σ) w
    · exact delta_zero_next_gamma_off C C' hrot hrec w hw hw1 k
    · exact delta_zero_fossil_off C C' hrot hrec w hw hw1 hwf k

/-- **The label difference is admissible** (origin label 1): consistency and arc constancy from both certificates
(one tiling), zero on unvisited cells from both `unvisited_zero` (one visited set), and the three zero conditions
from the anchors. -/
theorem delta_admissible (C : Certificate σ V 1) (C' : Certificate σ' V 1)
    (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)) (hrec : stageRecord σ V = stageRecord σ' V) :
    AdmissibleChange σ V (fun q => C.τ q + C'.τ q) := by
  refine ⟨fun p => ?_, fun p => ?_, fun x hx s => ?_, fun x hx s => delta_zero_gamma C C' hrot hrec x hx s,
    fun x hx s => delta_zero_next_gamma C C' hrot hrec x hx s,
    fun x hx s => delta_zero_companion C C' hrot hrec x hx s⟩
  · show C.τ (cross p) + C'.τ (cross p) = C.τ p + C'.τ p
    rw [C.cross_consistent, C'.cross_consistent]
  · have h' := C'.arc_constant p
    rw [tiling_eq_of_rotor hrot] at h'
    show C.τ ((tiling σ).internal p) + C'.τ ((tiling σ).internal p) = C.τ p + C'.τ p
    rw [C.arc_constant, h']
  · show C.τ ⟨x, s⟩ + C'.τ ⟨x, s⟩ = 0
    rw [C.unvisited_zero x hx s, C'.unvisited_zero x hx s, parity_add_zero]

end Converse

/-! ## The converse and the classification -/

/-- **σ' is the field constructed from σ and the label difference.** Only the two cell equations and the equal full
rotor fields are used (any visited sets, any origin labels): the parity of σ' is that of σ plus the sum of the
differences on the two entry sides, and a symbol is determined by its rotor and its parity. -/
theorem converse_field {σ σ' : SymbolField} {V V' : Cell → Bool} {o o' : Parity} (C : Certificate σ V o)
    (C' : Certificate σ' V' o') (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x)) :
    σ' = changedField σ (fun q => C.τ q + C'.τ q) := by
  funext x
  have hp : parity (σ' x) = parity (σ x) +
      ((C.τ ⟨x, (entryPair (oddColour x)).1⟩ + C'.τ ⟨x, (entryPair (oddColour x)).1⟩) +
        (C.τ ⟨x, (entryPair (oddColour x)).2⟩ + C'.τ ⟨x, (entryPair (oddColour x)).2⟩)) := by
    rw [C'.cell_equation x, C.cell_equation x]
    exact parity_cell_sum _ _ _ _
  by_cases h : changeMask (fun q => C.τ q + C'.τ q) x
  · have h1 : (C.τ ⟨x, (entryPair (oddColour x)).1⟩ + C'.τ ⟨x, (entryPair (oddColour x)).1⟩) +
        (C.τ ⟨x, (entryPair (oddColour x)).2⟩ + C'.τ ⟨x, (entryPair (oddColour x)).2⟩) = 1 :=
      (changeMask_iff (fun q => C.τ q + C'.τ q) x).mp h
    rw [h1] at hp
    rw [changedField_of h]
    exact eq_flip0_of_rotor_parity (σ x) (σ' x) (hrot x).symm hp
  · have h0 : (C.τ ⟨x, (entryPair (oddColour x)).1⟩ + C'.τ ⟨x, (entryPair (oddColour x)).1⟩) +
        (C.τ ⟨x, (entryPair (oddColour x)).2⟩ + C'.τ ⟨x, (entryPair (oddColour x)).2⟩) = 0 := by
      have hi := changeMask_indicator (fun q => C.τ q + C'.τ q) x
      rw [ite_eq_right h] at hi
      exact hi.symm
    rw [h0, parity_add_zero] at hp
    rw [changedField_of_not h]
    exact symbol_eq_of_rotor_parity (σ' x) (σ x) (hrot x) hp

/-- **C'.τ is exactly the constructed labels** C.τ + δ for δ := C.τ + C'.τ (an identity in `Parity`). -/
theorem converse_labels {σ σ' : SymbolField} {V V' : Cell → Bool} {o o' : Parity} (C : Certificate σ V o)
    (C' : Certificate σ' V' o') (q : LatticeHalfEdge) : C'.τ q = changedLabels C (fun q => C.τ q + C'.τ q) q :=
  parity_add_cancel_left (C.τ q) (C'.τ q)

/-- The constructed certificate for δ := C.τ + C'.τ carries exactly the labels of C' (origin label 1). -/
theorem converse_certificate_τ {σ σ' : SymbolField} {V : Cell → Bool} (C : Certificate σ V 1)
    (C' : Certificate σ' V 1) (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x))
    (hrec : stageRecord σ V = stageRecord σ' V) :
    (changedCertificate C (delta_admissible C C' hrot hrec)).τ = C'.τ :=
  funext fun q => (converse_labels C C' q).symm

/-- **The converse at origin label 1.** For certificates `C : Certificate σ V 1` and `C' : Certificate σ' V 1`
with the same visited set, equal full rotor fields and equal complete stored stage records, the label difference
δ := C.τ + C'.τ is an admissible change, σ' is exactly the field constructed from σ and δ, and C'.τ is exactly the
constructed labels at every half-edge. -/
theorem classification_converse {σ σ' : SymbolField} {V : Cell → Bool} (C : Certificate σ V 1)
    (C' : Certificate σ' V 1) (hrot : ∀ x, rotorOf (σ' x) = rotorOf (σ x))
    (hrec : stageRecord σ V = stageRecord σ' V) :
    AdmissibleChange σ V (fun q => C.τ q + C'.τ q) ∧ σ' = changedField σ (fun q => C.τ q + C'.τ q) ∧
      ∀ q, C'.τ q = C.τ q + (C.τ q + C'.τ q) :=
  ⟨delta_admissible C C' hrot hrec, converse_field C C' hrot, converse_labels C C'⟩

/-- **The classification of certified alternatives, at origin label 1.** For a certificate `C : Certificate σ V 1`
and a symbol field σ': σ' carries a certificate with the same visited set V and origin label 1
(`Nonempty (Certificate σ' V 1)`), has the same FULL rotor field and the same complete stored stage record as σ,
exactly when σ' = `changedField σ δ` for an admissible change δ. Same-record, same-full-rotor, same-visited
certified alternatives only: not reachable states, not returns of any start, not the operational input equivalence
relation. -/
theorem classification_iff {σ : SymbolField} {V : Cell → Bool} (C : Certificate σ V 1) (σ' : SymbolField) :
    (Nonempty (Certificate σ' V 1) ∧ (∀ x, rotorOf (σ' x) = rotorOf (σ x)) ∧ stageRecord σ V = stageRecord σ' V) ↔
      ∃ δ, AdmissibleChange σ V δ ∧ σ' = changedField σ δ := by
  constructor
  · rintro ⟨⟨C'⟩, hrot, hrec⟩
    exact ⟨_, delta_admissible C C' hrot hrec, converse_field C C' hrot⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨⟨changedCertificate C hδ⟩, rotorOf_changedField σ δ, (stageRecord_changedField hδ).symm⟩

end TurmiteLean.Parity
