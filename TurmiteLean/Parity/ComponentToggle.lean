import TurmiteLean.Parity.StageRecord

/-!
# The certificate-level component toggle

Everything is stated on the reviewed geometry — `Symbol`, `Parity`, `tiling`, the curve connectivity of the existing
`curveGraph` and the entry sides `entryPair`. No alternative curve model is introduced: a component is a
`curveGraph` component of `tiling σ`.

**Definitions** (as proposed in §9 of `docs/m6_current_data_determination_report.md`). `flip0` toggles bit 0 of a
symbol (0 ↔ 1, 2 ↔ 3); `toggleOn σ T` applies it on the cells satisfying T; `OneArcOn σ p x` holds when exactly one
of the two arcs of x — tested on its two entry sides, one per arc — lies on the component K of p; `toggleComponent
σ p` is `toggleOn σ (OneArcOn σ p)`; `memInd σ p q` is the membership indicator of K, as a parity.

**Item 1.** `rotorOf_flip0` and `parity_flip0` (the finite symbol identities); `connected_cross_iff` and
`connected_internal_iff` (membership of K is invariant along a physical edge and along a tile arc),
`connected_arcEntry_iff` (an arc is on K iff its entry side is), `memInd_cross`, `memInd_internal`;
`oneArc_indicator`, the cell identity [x one-arc] = [⟨x, e₁⟩ ∈ K] + [⟨x, e₂⟩ ∈ K] modulo 2; `oneArcOn_cell` (a
one-arc cell is a cell of K).

**Item 2: the stage equalities, each with its weakest hypothesis.** For every T the rotor field and the tiling are
unchanged (`rotorOf_toggleOn`, `tiling_toggleOn`), hence so are `OnGamma`, `visitCount`, `GammaCell`, connectivity
(`onGamma_toggleOn`, `visitCount_toggleOn`, `gammaCell_toggleOn`, `curveConnected_toggleOn`) and finite rotor
support (`finiteRotorSupport_toggleOn`). If no cell of T lies on Γ(σ) (`hT : ∀ x, T x → visitCount σ x = 0`), then
`Exchanged`, `AttachedAt`, `OnCompanion` and `CompanionCell` are unchanged at stage one and the lap commutes with the
toggle, `lapSymbols (toggleOn σ T) = toggleOn (lapSymbols σ) T` (`lapSymbols_toggleOn`); if moreover no cell of T
lies on Γ(lapSymbols σ) (`hT2`), the same holds at stage two (the `*_lap_toggleOn` theorems). If besides no cell of
T carries a half-edge of a companion attached by the lap of `lapSymbols σ` (`hPi`), the complete stored stage
records are equal, the dependent N and π included (`stageRecord_toggleOn`).

**Item 2: the component.** `StageAnchorFree σ V p`: every cell of K is visited and lies off `GammaCell σ`,
`GammaCell (lapSymbols σ)` and `CompanionCell (lapSymbols σ)` — the stage form of the reviewed
`ComponentCertificate.cells`, with visitedness. From it alone are DERIVED: `hT`, `hT2` and `hPi` for the one-arc
cells (`visitCount_zero_of_oneArc`, `visitCount_zero_lap_of_oneArc`, `not_companionCell_of_oneArc`), the exchange
and companion equalities at both stages (`toggleComponent_stages`), the record equality (`stageRecord_toggle`), the
origin exclusion — `axisEdge` is not on K (`not_connected_axisEdge`) — and the unvisited exclusion — no half-edge of
an unvisited cell is on K (`not_connected_of_unvisited`). None of these is assumed separately.

**The toggled certificate**, field by field, for an ARBITRARY origin label o: `toggledLabels C p q = C.τ q +
memInd σ p q`; `toggled_cross_consistent`, `toggled_arc_constant`, `toggled_cell_equation`, `toggled_origin`,
`toggled_unvisited`; `toggledCertificate C hK : Certificate (toggleComponent σ p) V o`, whose label at EVERY
half-edge is the original label plus the membership indicator (`toggledCertificate_τ`), hence flipped on K
(`toggledCertificate_τ_self`) and unchanged off K (`toggledCertificate_τ_off`). `certified_twin` bundles the rotor
fields, the tilings, the record equality and the certificate.

**The certificate class.** The certificate is the exact Lean `Certificate`, which carries no finiteness, reflection
or block-alignment clause. The twin keeps every rotor, hence finite rotor support (`finiteRotorSupport_toggleOn`),
and it satisfies H1 as the field of any certificate does (the reviewed `Certificate.h1`). It is not claimed to be
block-aligned (a toggled symbol is odd exactly when the original one is even) or to be a return state of any start.
Identifying the Lean certificates with the manuscript's finite class needs further hypotheses, which are not
formalised here; the correspondence report lists them.

Not claimed: certificate uniqueness, anchor completeness, a concrete example, symmetric toggles, reachability,
automatic budgets, extraction or residual elimination.
-/

namespace TurmiteLean.Parity

/-! ## Bit 0 of a symbol -/

/-- Toggle bit 0 of a symbol: 0 ↔ 1 and 2 ↔ 3 (the rotor block is kept, the parity flips). -/
def flip0 (a : Symbol) : Symbol := if a.val % 2 = 0 then a + 1 else a + 3

/-- `flip0` keeps the rotor (a four-case table). -/
theorem rotorOf_flip0 (a : Symbol) : rotorOf (flip0 a) = rotorOf a := by
  revert a; decide

/-- `flip0` complements the parity (a four-case table). -/
theorem parity_flip0 (a : Symbol) : parity (flip0 a) = parity a + 1 := by
  revert a; decide

/-- Rearranging four parities (a sixteen-case table). -/
theorem parity_add_add_comm (a b c d : Parity) : a + b + (c + d) = a + c + (b + d) := by
  revert a b c d; decide

open Classical

/-! ## The field toggle -/

/-- The field σ with bit 0 toggled on the cells satisfying T. -/
noncomputable def toggleOn (σ : SymbolField) (T : Cell → Prop) : SymbolField :=
  fun x => if T x then flip0 (σ x) else σ x

theorem toggleOn_of (σ : SymbolField) {T : Cell → Prop} {x : Cell} (h : T x) : toggleOn σ T x = flip0 (σ x) :=
  ite_eq_left h

theorem toggleOn_of_not (σ : SymbolField) {T : Cell → Prop} {x : Cell} (h : ¬ T x) : toggleOn σ T x = σ x :=
  ite_eq_right h

/-- The toggle keeps every rotor. -/
theorem rotorOf_toggleOn (σ : SymbolField) (T : Cell → Prop) (x : Cell) :
    rotorOf (toggleOn σ T x) = rotorOf (σ x) := by
  by_cases h : T x
  · rw [toggleOn_of σ h, rotorOf_flip0]
  · rw [toggleOn_of_not σ h]

/-- The toggle complements the parity exactly on T. -/
theorem parity_toggleOn (σ : SymbolField) (T : Cell → Prop) (x : Cell) :
    parity (toggleOn σ T x) = parity (σ x) + (if T x then 1 else 0) := by
  by_cases h : T x
  · rw [toggleOn_of σ h, ite_eq_left h, parity_flip0]
  · rw [toggleOn_of_not σ h, ite_eq_right h, parity_add_zero]

/-- The toggle keeps the frozen tiling (it is a function of the rotors). -/
theorem tiling_toggleOn (σ : SymbolField) (T : Cell → Prop) : tiling (toggleOn σ T) = tiling σ := by
  show rotorConfiguration (fun c => rotorOf (toggleOn σ T c)) = rotorConfiguration (fun c => rotorOf (σ c))
  exact congrArg rotorConfiguration (funext (rotorOf_toggleOn σ T))

/-- Finite rotor support is unchanged (a statement about rotors only). -/
theorem finiteRotorSupport_toggleOn (σ : SymbolField) (T : Cell → Prop) :
    FiniteRotorSupport (toggleOn σ T) ↔ FiniteRotorSupport σ :=
  Iff.of_eq (congrArg (fun f : Cell → Rotor => FinitePorts {x : Cell // f x = .right})
    (funext (rotorOf_toggleOn σ T)))

/-! ## The component, its one-arc cells and its membership indicator -/

/-- The cells with exactly one arc on the T_σ component of p (tested on the two entry sides, one per arc). -/
def OneArcOn (σ : SymbolField) (p : LatticeHalfEdge) (x : Cell) : Prop :=
  ¬ ((tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).1⟩ ↔
      (tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).2⟩)

/-- The toggle of the component of p: bit 0 flipped exactly on the cells with one arc on it. -/
noncomputable def toggleComponent (σ : SymbolField) (p : LatticeHalfEdge) : SymbolField :=
  toggleOn σ (OneArcOn σ p)

theorem tiling_toggleComponent (σ : SymbolField) (p : LatticeHalfEdge) :
    tiling (toggleComponent σ p) = tiling σ :=
  tiling_toggleOn σ (OneArcOn σ p)

/-- The membership indicator of the T_σ component of p, as a parity: 1 at the half-edges curve-connected to p in
`tiling σ`, 0 elsewhere. -/
noncomputable def memInd (σ : SymbolField) (p q : LatticeHalfEdge) : Parity :=
  if (tiling σ).CurveConnected p q then 1 else 0

theorem memInd_of (σ : SymbolField) (p q : LatticeHalfEdge) (h : (tiling σ).CurveConnected p q) :
    memInd σ p q = 1 :=
  ite_eq_left h

theorem memInd_of_not (σ : SymbolField) (p q : LatticeHalfEdge) (h : ¬ (tiling σ).CurveConnected p q) :
    memInd σ p q = 0 :=
  ite_eq_right h

/-- Membership of a component is invariant along a physical edge (the segment matching is `cross`). -/
theorem connected_cross_iff (T : Configuration) (p q : LatticeHalfEdge) :
    T.CurveConnected p (cross q) ↔ T.CurveConnected p q := by
  constructor
  · intro h
    have h' : T.CurveConnected p (cross (cross q)) := h.segment
    rw [cross_involutive] at h'
    exact h'
  · intro h
    exact h.segment

/-- Membership of a component is invariant along a tile arc (the repairing matching is `internal`). -/
theorem connected_internal_iff (T : Configuration) (p q : LatticeHalfEdge) :
    T.CurveConnected p (T.internal q) ↔ T.CurveConnected p q := by
  constructor
  · intro h
    have h' : T.CurveConnected p (T.internal (T.internal q)) := h.repairing
    rw [Configuration.internal_involutive] at h'
    exact h'
  · intro h
    exact h.repairing

/-- An arc lies on the component iff its entry side does (`arcEntry_mem`: the entry side of the arc of s is s or
its mate). -/
theorem connected_arcEntry_iff (σ : SymbolField) (p : LatticeHalfEdge) (x : Cell) (s : Side) :
    (tiling σ).CurveConnected p ⟨x, arcEntry (oddColour x) (tiling σ x) s⟩ ↔ (tiling σ).CurveConnected p ⟨x, s⟩ := by
  rcases arcEntry_mem (oddColour x) (tiling σ x) s with h | h
  · rw [h]
  · rw [h]
    exact connected_internal_iff (tiling σ) p ⟨x, s⟩

theorem memInd_cross (σ : SymbolField) (p q : LatticeHalfEdge) : memInd σ p (cross q) = memInd σ p q := by
  by_cases h : (tiling σ).CurveConnected p q
  · rw [memInd_of σ p (cross q) ((connected_cross_iff (tiling σ) p q).mpr h), memInd_of σ p q h]
  · rw [memInd_of_not σ p (cross q) (fun h' => h ((connected_cross_iff (tiling σ) p q).mp h')),
      memInd_of_not σ p q h]

theorem memInd_internal (σ : SymbolField) (p q : LatticeHalfEdge) :
    memInd σ p ((tiling σ).internal q) = memInd σ p q := by
  by_cases h : (tiling σ).CurveConnected p q
  · rw [memInd_of σ p _ ((connected_internal_iff (tiling σ) p q).mpr h), memInd_of σ p q h]
  · rw [memInd_of_not σ p _ (fun h' => h ((connected_internal_iff (tiling σ) p q).mp h')), memInd_of_not σ p q h]

/-- **The cell identity.** The one-arc indicator of a cell is the sum, modulo 2, of the membership indicators of
its two arcs (stated on the two entry sides, one per arc). -/
theorem oneArc_indicator (σ : SymbolField) (p : LatticeHalfEdge) (x : Cell) :
    (if OneArcOn σ p x then (1 : Parity) else 0) =
      memInd σ p ⟨x, (entryPair (oddColour x)).1⟩ + memInd σ p ⟨x, (entryPair (oddColour x)).2⟩ := by
  by_cases h1 : (tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).1⟩ <;>
    by_cases h2 : (tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).2⟩
  · have hn : ¬ OneArcOn σ p x := fun h => h ⟨fun _ => h2, fun _ => h1⟩
    rw [ite_eq_right hn, memInd_of σ p _ h1, memInd_of σ p _ h2]
    decide
  · have hy : OneArcOn σ p x := fun h => h2 (h.mp h1)
    rw [ite_eq_left hy, memInd_of σ p _ h1, memInd_of_not σ p _ h2]
    decide
  · have hy : OneArcOn σ p x := fun h => h1 (h.mpr h2)
    rw [ite_eq_left hy, memInd_of_not σ p _ h1, memInd_of σ p _ h2]
    decide
  · have hn : ¬ OneArcOn σ p x := fun h => h ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩
    rw [ite_eq_right hn, memInd_of_not σ p _ h1, memInd_of_not σ p _ h2]
    decide

/-- A one-arc cell is a cell of the component. -/
theorem oneArcOn_cell {σ : SymbolField} {p : LatticeHalfEdge} {x : Cell} (h : OneArcOn σ p x) :
    ∃ s, (tiling σ).CurveConnected p ⟨x, s⟩ := by
  by_cases h1 : (tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).1⟩
  · exact ⟨_, h1⟩
  · by_cases h2 : (tiling σ).CurveConnected p ⟨x, (entryPair (oddColour x)).2⟩
    · exact ⟨_, h2⟩
    · exact (h ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩).elim

/-! ## Stage one: what a toggle keeps -/

theorem onGamma_toggleOn (σ : SymbolField) (T : Cell → Prop) : OnGamma (toggleOn σ T) = OnGamma σ := by
  show (fun q => (tiling (toggleOn σ T)).CurveConnected axisEdge q) = (fun q => (tiling σ).CurveConnected axisEdge q)
  rw [tiling_toggleOn]

theorem gammaCell_toggleOn (σ : SymbolField) (T : Cell → Prop) : GammaCell (toggleOn σ T) = GammaCell σ := by
  show (fun x => ∃ s, OnGamma (toggleOn σ T) ⟨x, s⟩) = (fun x => ∃ s, OnGamma σ ⟨x, s⟩)
  rw [onGamma_toggleOn]

theorem curveConnected_toggleOn (σ : SymbolField) (T : Cell → Prop) :
    (tiling (toggleOn σ T)).CurveConnected = (tiling σ).CurveConnected := by
  rw [tiling_toggleOn]

theorem visitCount_toggleOn (σ : SymbolField) (T : Cell → Prop) : visitCount (toggleOn σ T) = visitCount σ := by
  have hg : gammaIndicator (toggleOn σ T) = gammaIndicator σ := by
    show (fun q => if OnGamma (toggleOn σ T) q then 1 else 0) = (fun q => if OnGamma σ q then 1 else 0)
    rw [onGamma_toggleOn]
  show (fun x => gammaIndicator (toggleOn σ T) ⟨x, (entryPair (oddColour x)).1⟩ +
      gammaIndicator (toggleOn σ T) ⟨x, (entryPair (oddColour x)).2⟩) =
    (fun x => gammaIndicator σ ⟨x, (entryPair (oddColour x)).1⟩ + gammaIndicator σ ⟨x, (entryPair (oddColour x)).2⟩)
  rw [hg]

/-- **The lap commutes with a toggle off Γ(σ).** If no cell of T lies on Γ(σ), the lap adds nothing on T, so
lapping the toggled field is toggling the lapped field. -/
theorem lapSymbols_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0) :
    lapSymbols (toggleOn σ T) = toggleOn (lapSymbols σ) T := by
  funext x
  show toggleOn σ T x + increment (visitCount (toggleOn σ T) x) = toggleOn (lapSymbols σ) T x
  rw [visitCount_toggleOn]
  by_cases h : T x
  · rw [toggleOn_of σ h, toggleOn_of (lapSymbols σ) h]
    show flip0 (σ x) + increment (visitCount σ x) = flip0 (σ x + increment (visitCount σ x))
    rw [hT x h, add_increment_zero (flip0 (σ x)), add_increment_zero (σ x)]
  · rw [toggleOn_of_not σ h, toggleOn_of_not (lapSymbols σ) h]
    rfl

/-- The exchange set is unchanged by a toggle off Γ(σ): both rotors in `Exchanged` are unchanged. -/
theorem exchanged_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0) :
    Exchanged (toggleOn σ T) = Exchanged σ := by
  funext x
  show (rotorOf (lapSymbols (toggleOn σ T) x) ≠ rotorOf (toggleOn σ T x)) =
    (rotorOf (lapSymbols σ x) ≠ rotorOf (σ x))
  rw [lapSymbols_toggleOn σ T hT, rotorOf_toggleOn (lapSymbols σ) T x, rotorOf_toggleOn σ T x]

theorem attachedAt_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0) :
    AttachedAt (toggleOn σ T) = AttachedAt σ := by
  show (fun x u => visitCount (toggleOn σ T) x = 1 ∧ Exchanged (toggleOn σ T) x ∧ ¬ OnGamma (toggleOn σ T) ⟨x, u⟩) =
    (fun x u => visitCount σ x = 1 ∧ Exchanged σ x ∧ ¬ OnGamma σ ⟨x, u⟩)
  rw [visitCount_toggleOn, exchanged_toggleOn σ T hT, onGamma_toggleOn]

theorem onCompanion_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0) :
    OnCompanion (toggleOn σ T) = OnCompanion σ := by
  show (fun q => ∃ x u, AttachedAt (toggleOn σ T) x u ∧ (tiling (toggleOn σ T)).CurveConnected ⟨x, u⟩ q) =
    (fun q => ∃ x u, AttachedAt σ x u ∧ (tiling σ).CurveConnected ⟨x, u⟩ q)
  rw [attachedAt_toggleOn σ T hT, tiling_toggleOn]

theorem companionCell_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0) :
    CompanionCell (toggleOn σ T) = CompanionCell σ := by
  show (fun x => ∃ s, OnCompanion (toggleOn σ T) ⟨x, s⟩) = (fun x => ∃ s, OnCompanion σ ⟨x, s⟩)
  rw [onCompanion_toggleOn σ T hT]

/-! ## Stage two: the lapped field -/

theorem tiling_lap_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0) :
    tiling (lapSymbols (toggleOn σ T)) = tiling (lapSymbols σ) := by
  rw [lapSymbols_toggleOn σ T hT, tiling_toggleOn]

theorem onGamma_lap_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0) :
    OnGamma (lapSymbols (toggleOn σ T)) = OnGamma (lapSymbols σ) := by
  rw [lapSymbols_toggleOn σ T hT, onGamma_toggleOn]

theorem visitCount_lap_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0) :
    visitCount (lapSymbols (toggleOn σ T)) = visitCount (lapSymbols σ) := by
  rw [lapSymbols_toggleOn σ T hT, visitCount_toggleOn]

theorem exchanged_lap_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0)
    (hT2 : ∀ x, T x → visitCount (lapSymbols σ) x = 0) :
    Exchanged (lapSymbols (toggleOn σ T)) = Exchanged (lapSymbols σ) := by
  rw [lapSymbols_toggleOn σ T hT, exchanged_toggleOn (lapSymbols σ) T hT2]

theorem attachedAt_lap_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0)
    (hT2 : ∀ x, T x → visitCount (lapSymbols σ) x = 0) :
    AttachedAt (lapSymbols (toggleOn σ T)) = AttachedAt (lapSymbols σ) := by
  rw [lapSymbols_toggleOn σ T hT, attachedAt_toggleOn (lapSymbols σ) T hT2]

theorem onCompanion_lap_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0)
    (hT2 : ∀ x, T x → visitCount (lapSymbols σ) x = 0) :
    OnCompanion (lapSymbols (toggleOn σ T)) = OnCompanion (lapSymbols σ) := by
  rw [lapSymbols_toggleOn σ T hT, onCompanion_toggleOn (lapSymbols σ) T hT2]

theorem companionCell_lap_toggleOn (σ : SymbolField) (T : Cell → Prop) (hT : ∀ x, T x → visitCount σ x = 0)
    (hT2 : ∀ x, T x → visitCount (lapSymbols σ) x = 0) :
    CompanionCell (lapSymbols (toggleOn σ T)) = CompanionCell (lapSymbols σ) := by
  rw [lapSymbols_toggleOn σ T hT, companionCell_toggleOn (lapSymbols σ) T hT2]

/-- **Equal stored stage records.** If no cell of T lies on Γ(σ) (`hT`) or on Γ(lapSymbols σ) (`hT2`), and no cell
of a companion attached by the lap of `lapSymbols σ` is in T (`hPi`), the toggled field has the same stored record
for every visited set: the eight arc, count and exchange fields by the stage equalities (the T_{i+1} ones through
`lapSymbols_toggleOn`), N because V is the same, and π because the Π domain lies on those companions
(`stageRecord_piDom`), off T. -/
theorem stageRecord_toggleOn (σ : SymbolField) (T : Cell → Prop) (V : Cell → Bool)
    (hT : ∀ x, T x → visitCount σ x = 0) (hT2 : ∀ x, T x → visitCount (lapSymbols σ) x = 0)
    (hPi : ∀ x, CompanionCell (lapSymbols σ) x → ¬ T x) :
    stageRecord (toggleOn σ T) V = stageRecord σ V := by
  refine StoredArcState.mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show arcsOf (tiling (toggleOn σ T)) (OnGamma (toggleOn σ T)) = arcsOf (tiling σ) (OnGamma σ)
    rw [tiling_toggleOn, onGamma_toggleOn]
  · show arcsOf (tiling (toggleOn σ T)) (OnCompanion (toggleOn σ T)) = arcsOf (tiling σ) (OnCompanion σ)
    rw [tiling_toggleOn, onCompanion_toggleOn σ T hT]
  · show arcsOf (tiling (lapSymbols (toggleOn σ T))) (OnGamma (lapSymbols (toggleOn σ T))) =
      arcsOf (tiling (lapSymbols σ)) (OnGamma (lapSymbols σ))
    rw [tiling_lap_toggleOn σ T hT, onGamma_lap_toggleOn σ T hT]
  · show arcsOf (tiling (lapSymbols (toggleOn σ T))) (OnCompanion (lapSymbols (toggleOn σ T))) =
      arcsOf (tiling (lapSymbols σ)) (OnCompanion (lapSymbols σ))
    rw [tiling_lap_toggleOn σ T hT, onCompanion_lap_toggleOn σ T hT hT2]
  · exact visitCount_toggleOn σ T
  · exact exchanged_toggleOn σ T hT
  · exact visitCount_lap_toggleOn σ T hT
  · exact exchanged_lap_toggleOn σ T hT hT2
  · intro _ _ _
    rfl
  · intro x _ hx'
    show parity (toggleOn σ T x) = parity (σ x)
    rw [toggleOn_of_not σ (hPi x (stageRecord_piDom σ V x hx'))]

/-! ## The component hypothesis and what it gives -/

/-- **Stage-form anchor-freeness of the component of p**: every cell of it is visited (V) and lies off Γ(σ), off
Γ(lapSymbols σ) and off the cells of the companions attached by the lap of `lapSymbols σ` — the stage form of the
reviewed `ComponentCertificate.cells` (its first three clauses), with visitedness. -/
def StageAnchorFree (σ : SymbolField) (V : Cell → Bool) (p : LatticeHalfEdge) : Prop :=
  ∀ (w : Cell) (s : Side), (tiling σ).CurveConnected p ⟨w, s⟩ →
    V w = true ∧ ¬ GammaCell σ w ∧ ¬ GammaCell (lapSymbols σ) w ∧ ¬ CompanionCell (lapSymbols σ) w

section Anchor
variable {σ : SymbolField} {V : Cell → Bool} {p : LatticeHalfEdge}

/-- On a one-arc cell, Γ(σ) passes nothing (derived from `StageAnchorFree`). -/
theorem visitCount_zero_of_oneArc (hK : StageAnchorFree σ V p) {x : Cell} (hx : OneArcOn σ p x) :
    visitCount σ x = 0 := by
  obtain ⟨s, hs⟩ := oneArcOn_cell hx
  exact (not_gammaCell_iff σ x).mp (hK x s hs).2.1

/-- On a one-arc cell, Γ(lapSymbols σ) passes nothing (derived from `StageAnchorFree`). -/
theorem visitCount_zero_lap_of_oneArc (hK : StageAnchorFree σ V p) {x : Cell} (hx : OneArcOn σ p x) :
    visitCount (lapSymbols σ) x = 0 := by
  obtain ⟨s, hs⟩ := oneArcOn_cell hx
  exact (not_gammaCell_iff (lapSymbols σ) x).mp (hK x s hs).2.2.1

/-- A one-arc cell is not a cell of a companion attached by the lap of `lapSymbols σ` (derived). -/
theorem not_companionCell_of_oneArc (hK : StageAnchorFree σ V p) {x : Cell} (hx : OneArcOn σ p x) :
    ¬ CompanionCell (lapSymbols σ) x := by
  obtain ⟨s, hs⟩ := oneArcOn_cell hx
  exact (hK x s hs).2.2.2

/-- **The origin exclusion, derived**: the axis edge is not on the component — otherwise p would lie on Γ(σ) and
its own cell would be a cell of Γ(σ). -/
theorem not_connected_axisEdge (hK : StageAnchorFree σ V p) : ¬ (tiling σ).CurveConnected p axisEdge := by
  intro h
  have hg : OnGamma σ p := (tiling σ).curveGraph.connected_symm h
  exact (hK p.cell p.side (.refl _)).2.1 ⟨p.side, hg⟩

/-- **The unvisited exclusion, derived**: no half-edge of an unvisited cell is on the component. -/
theorem not_connected_of_unvisited (hK : StageAnchorFree σ V p) {x : Cell} (hx : V x = false) (s : Side) :
    ¬ (tiling σ).CurveConnected p ⟨x, s⟩ :=
  fun h => Bool.false_ne_true (hx.symm.trans (hK x s h).1)

/-- **The exchange and companion equalities at both stages, derived from `StageAnchorFree` alone**: for the twin
σ' := `toggleComponent σ p`, the stage-one Γ, visit counts, exchange set, companions and their cells are those of σ;
the lap commutes with the toggle; and the stage-two tiling, Γ, visit counts, exchange set, companions and their
cells are those of `lapSymbols σ`. -/
theorem toggleComponent_stages (hK : StageAnchorFree σ V p) :
    OnGamma (toggleComponent σ p) = OnGamma σ ∧ visitCount (toggleComponent σ p) = visitCount σ ∧
      Exchanged (toggleComponent σ p) = Exchanged σ ∧ OnCompanion (toggleComponent σ p) = OnCompanion σ ∧
      CompanionCell (toggleComponent σ p) = CompanionCell σ ∧
      lapSymbols (toggleComponent σ p) = toggleOn (lapSymbols σ) (OneArcOn σ p) ∧
      tiling (lapSymbols (toggleComponent σ p)) = tiling (lapSymbols σ) ∧
      OnGamma (lapSymbols (toggleComponent σ p)) = OnGamma (lapSymbols σ) ∧
      visitCount (lapSymbols (toggleComponent σ p)) = visitCount (lapSymbols σ) ∧
      Exchanged (lapSymbols (toggleComponent σ p)) = Exchanged (lapSymbols σ) ∧
      OnCompanion (lapSymbols (toggleComponent σ p)) = OnCompanion (lapSymbols σ) ∧
      CompanionCell (lapSymbols (toggleComponent σ p)) = CompanionCell (lapSymbols σ) := by
  have hT : ∀ x, OneArcOn σ p x → visitCount σ x = 0 := fun _ hx => visitCount_zero_of_oneArc hK hx
  have hT2 : ∀ x, OneArcOn σ p x → visitCount (lapSymbols σ) x = 0 := fun _ hx => visitCount_zero_lap_of_oneArc hK hx
  exact ⟨onGamma_toggleOn σ _, visitCount_toggleOn σ _, exchanged_toggleOn σ _ hT, onCompanion_toggleOn σ _ hT,
    companionCell_toggleOn σ _ hT, lapSymbols_toggleOn σ _ hT, tiling_lap_toggleOn σ _ hT,
    onGamma_lap_toggleOn σ _ hT, visitCount_lap_toggleOn σ _ hT, exchanged_lap_toggleOn σ _ hT hT2,
    onCompanion_lap_toggleOn σ _ hT hT2, companionCell_lap_toggleOn σ _ hT hT2⟩

/-- **The twin has the same stored stage record**, all ten fields, derived from `StageAnchorFree` (its three
hypotheses `hT`, `hT2`, `hPi` for the one-arc cells); the record's own V is unchanged. -/
theorem stageRecord_toggle (hK : StageAnchorFree σ V p) : stageRecord (toggleComponent σ p) V = stageRecord σ V :=
  stageRecord_toggleOn σ (OneArcOn σ p) V (fun _ hx => visitCount_zero_of_oneArc hK hx)
    (fun _ hx => visitCount_zero_lap_of_oneArc hK hx) (fun _ hc hx => not_companionCell_of_oneArc hK hx hc)

end Anchor

/-! ## The toggled certificate, field by field -/

section Toggled
variable {σ : SymbolField} {V : Cell → Bool} {o : Parity}

/-- The toggled labels: the original label plus the membership indicator of the component of p. -/
noncomputable def toggledLabels (C : Certificate σ V o) (p : LatticeHalfEdge) : Labels :=
  fun q => C.τ q + memInd σ p q

theorem toggled_cross_consistent (C : Certificate σ V o) (p q : LatticeHalfEdge) :
    toggledLabels C p (cross q) = toggledLabels C p q := by
  show C.τ (cross q) + memInd σ p (cross q) = C.τ q + memInd σ p q
  rw [C.cross_consistent, memInd_cross]

theorem toggled_arc_constant (C : Certificate σ V o) (p q : LatticeHalfEdge) :
    toggledLabels C p ((tiling (toggleComponent σ p)).internal q) = toggledLabels C p q := by
  rw [tiling_toggleComponent]
  show C.τ ((tiling σ).internal q) + memInd σ p ((tiling σ).internal q) = C.τ q + memInd σ p q
  rw [C.arc_constant, memInd_internal]

/-- The cell equation of the toggled pair: the parity flips exactly on the one-arc cells, which is the sum of the
two arc indicators (`oneArc_indicator`). -/
theorem toggled_cell_equation (C : Certificate σ V o) (p : LatticeHalfEdge) (x : Cell) :
    parity (toggleComponent σ p x) =
      toggledLabels C p ⟨x, (entryPair (oddColour x)).1⟩ + toggledLabels C p ⟨x, (entryPair (oddColour x)).2⟩ := by
  show parity (toggleOn σ (OneArcOn σ p) x) =
    (C.τ ⟨x, (entryPair (oddColour x)).1⟩ + memInd σ p ⟨x, (entryPair (oddColour x)).1⟩) +
      (C.τ ⟨x, (entryPair (oddColour x)).2⟩ + memInd σ p ⟨x, (entryPair (oddColour x)).2⟩)
  rw [parity_toggleOn, C.cell_equation x, oneArc_indicator,
    parity_add_add_comm (C.τ ⟨x, (entryPair (oddColour x)).1⟩) (C.τ ⟨x, (entryPair (oddColour x)).2⟩)
      (memInd σ p ⟨x, (entryPair (oddColour x)).1⟩) (memInd σ p ⟨x, (entryPair (oddColour x)).2⟩)]

/-- The origin label is kept: the axis edge is off the component (`not_connected_axisEdge`, derived). -/
theorem toggled_origin (C : Certificate σ V o) {p : LatticeHalfEdge} (hK : StageAnchorFree σ V p) :
    toggledLabels C p axisEdge = o := by
  show C.τ axisEdge + memInd σ p axisEdge = o
  rw [memInd_of_not σ p axisEdge (not_connected_axisEdge hK), C.origin_label, parity_add_zero]

/-- Unvisited cells keep the label 0: they carry no half-edge of the component (`not_connected_of_unvisited`,
derived). -/
theorem toggled_unvisited (C : Certificate σ V o) {p : LatticeHalfEdge} (hK : StageAnchorFree σ V p) (x : Cell)
    (hx : V x = false) (s : Side) : toggledLabels C p ⟨x, s⟩ = 0 := by
  show C.τ ⟨x, s⟩ + memInd σ p ⟨x, s⟩ = 0
  rw [memInd_of_not σ p ⟨x, s⟩ (not_connected_of_unvisited hK hx s), C.unvisited_zero x hx s, parity_add_zero]

/-- **The toggled certificate** of the exact Lean class `Certificate (toggleComponent σ p) V o`, for an arbitrary
origin label o, built field by field. -/
noncomputable def toggledCertificate (C : Certificate σ V o) {p : LatticeHalfEdge} (hK : StageAnchorFree σ V p) :
    Certificate (toggleComponent σ p) V o where
  τ := toggledLabels C p
  cross_consistent := toggled_cross_consistent C p
  arc_constant := toggled_arc_constant C p
  cell_equation := toggled_cell_equation C p
  origin_label := toggled_origin C hK
  unvisited_zero := toggled_unvisited C hK

/-- **The label law at EVERY half-edge**: the toggled label is the original label plus the half-edge's membership
indicator of the component of p. -/
theorem toggledCertificate_τ (C : Certificate σ V o) {p : LatticeHalfEdge} (hK : StageAnchorFree σ V p)
    (q : LatticeHalfEdge) : (toggledCertificate C hK).τ q = C.τ q + memInd σ p q :=
  rfl

theorem toggledCertificate_τ_self (C : Certificate σ V o) {p : LatticeHalfEdge} (hK : StageAnchorFree σ V p) :
    (toggledCertificate C hK).τ p = C.τ p + 1 := by
  rw [toggledCertificate_τ, memInd_of σ p p (.refl _)]

theorem toggledCertificate_τ_off (C : Certificate σ V o) {p : LatticeHalfEdge} (hK : StageAnchorFree σ V p)
    (q : LatticeHalfEdge) (hq : ¬ (tiling σ).CurveConnected p q) : (toggledCertificate C hK).τ q = C.τ q := by
  rw [toggledCertificate_τ, memInd_of_not σ p q hq, parity_add_zero]

end Toggled

/-- **Lemma B, the certificate-level toggle** (arbitrary origin label o). For a certificate C of (σ, V, o) and a
component whose cells are visited and avoid `GammaCell σ`, `GammaCell (lapSymbols σ)` and
`CompanionCell (lapSymbols σ)` (`StageAnchorFree`), the twin `toggleComponent σ p` has the same rotor field and
tiling and the same complete stored stage record, and carries a certificate of the exact Lean class with the same
visited set and origin label whose label at every half-edge is C's plus the membership indicator — flipped at p,
unchanged off the component. The origin exclusion and the unvisited exclusion are derived inside, not assumed. -/
theorem certified_twin (σ : SymbolField) (V : Cell → Bool) (o : Parity) (C : Certificate σ V o)
    (p : LatticeHalfEdge) (hK : StageAnchorFree σ V p) :
    (∀ x, rotorOf (toggleComponent σ p x) = rotorOf (σ x)) ∧ tiling (toggleComponent σ p) = tiling σ ∧
      stageRecord (toggleComponent σ p) V = stageRecord σ V ∧
      ∃ C' : Certificate (toggleComponent σ p) V o,
        (∀ q, C'.τ q = C.τ q + memInd σ p q) ∧ C'.τ p = C.τ p + 1 ∧
          ∀ q, ¬ (tiling σ).CurveConnected p q → C'.τ q = C.τ q :=
  ⟨rotorOf_toggleOn σ (OneArcOn σ p), tiling_toggleComponent σ p, stageRecord_toggle hK,
    toggledCertificate C hK, toggledCertificate_τ C hK, toggledCertificate_τ_self C hK, toggledCertificate_τ_off C hK⟩

end TurmiteLean.Parity
