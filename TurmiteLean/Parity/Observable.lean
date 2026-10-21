import TurmiteLean.Parity.DecisionDomains

/-!
# The observable state and state-only parity recovery

`ObservableState` is M6's one-step state S_i = D₂′(i) as a record with no hidden input: its type mentions no
start σ₀, no return index, no walker history and no global crossing label. It carries exactly the stored fields
of M6_DEPENDENCY_GRAPH.md §0 — G0, c0, F0, att (lap i), G1, c1, F1, fos (lap i+1), the restricted visitedness
N and the restricted parity π — and nothing else. The domains of the two partial fields are derived from the
record's own arc sets (`ArcCells`, `ObsPi`, `ObsK2`, `ObsN`): Π is the stored fossil-cell superset off the two
origin curves (never narrowed to Γ_{i+2} or U_i), K2 = cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ Π, dom(N) = K2 ∪ its
4-neighbours. `N` and `π` are functions on the subtypes of those domains, so no off-domain payload exists.

Representation and proved scope (clarification recorded in the stored-arcs milestone's report). The four
curve fields G0, att, G1, fos are HALF-EDGE MEMBERSHIP predicates (`LatticeHalfEdge → Prop`), not the frozen
validator's (cell, corner) arcs: a predicate records which half-edges lie on the stored curves and, when all
four sides of a cell occur in one predicate (a cell passed twice by Γ_i, or carrying two arcs of one companion
collection), it does not by itself say how the four sides pair into two arcs. Timing: G0, c0, F0, att describe
the return T_i (lap i); G1, c1, F1, fos describe T_{i+1} (lap i+1); N and π are at T_i. Every theorem of this
module and of `Anchors.lean` reads these fields only through membership tests at NAMED half-edges (the domain
tests and the arc tests `G1 ⟨w, k⟩`, `fos ⟨w, k⟩`), which is all the parity-recovery and anchor results need;
no theorem here recovers a tile or a rotor from them, and none is claimed. The faithful stored-arc
representation (cell/corner arcs), its erasure to this record, and the K1 tile/rotor recovery are in
`StoredArcs.lean`; the domain-restricted lookups in `Lookups.lean`.

`Realises S σ₀ i` is the separate realisation relation: every field of `S` equals the corresponding field of
the semantic projection `storedProjection σ₀ i` of the previous milestone (the partial fields on their
coinciding domains). `observe σ₀ i` is the record of the actual return T_i of a block-aligned start — its
fields are the projection's, which are the actual return state's by `W_returnTime` (`observe_actual`) — and
`observe_realises` proves the relation. The relation identifies the permitted stored fields; it assumes nothing
about decoders or anchors.

The decoders `recoverParity0` (σ_i mod 2, origin-curve cells first) and `recoverParity2` (σ_{i+2} mod 2, the
frozen validator's priority: Γ_{i+1} first with `[c1 = 1 ∧ x ∉ F1]`, then Γ_i with `[c0 = 1 ∧ x ∉ F0]`, then the
stored π) select their branch by the record's own domain tests only and return `none` off K2.
`recoverParity0_correct`/`recoverParity2_correct` prove them on K2 for every realising block-aligned return,
from the exact symbol increments (T2) and H1; `overlap_reconciled` reconciles the two stored descriptions on
cells of both origin curves; `parity_ext` is the extensionality: two actual returns realising one record
receive the same parities on its known domain.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Domains derived from stored arc sets -/

/-- The cells carrying a half-edge of a stored arc set. -/
def ArcCells (A : LatticeHalfEdge → Prop) (x : Cell) : Prop := ∃ s, A ⟨x, s⟩

section Derived
variable (G0 G1 fos : LatticeHalfEdge → Prop)

/-- Π from the record's own fields: the stored fossil-cell superset off both origin curves. -/
def ObsPi (x : Cell) : Prop := ArcCells fos x ∧ ¬ ArcCells G0 x ∧ ¬ ArcCells G1 x

/-- K2 from the record's own fields: cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ Π. -/
def ObsK2 (x : Cell) : Prop := ArcCells G0 x ∨ ArcCells G1 x ∨ ObsPi G0 G1 fos x

/-- dom(N) from the record's own fields: K2 and its 4-neighbours. -/
def ObsN (x : Cell) : Prop := ObsK2 G0 G1 fos x ∨ ∃ s, ObsK2 G0 G1 fos (neighbour x s)

end Derived

/-! ## The observable state -/

/-- M6's stored fields and nothing else. The partial fields `N` and `π` live on the domains derived from the
record's own arc sets; the type carries no start, history or global label. -/
structure ObservableState where
  G0 : LatticeHalfEdge → Prop
  c0 : Cell → Nat
  F0 : Cell → Prop
  att : LatticeHalfEdge → Prop
  G1 : LatticeHalfEdge → Prop
  c1 : Cell → Nat
  F1 : Cell → Prop
  fos : LatticeHalfEdge → Prop
  N : {x : Cell // ObsN G0 G1 fos x} → Bool
  π : {x : Cell // ObsPi G0 G1 fos x} → Parity

namespace ObservableState
variable (S : ObservableState)

/-- cells(Γ_i) as stored. -/
abbrev Gamma0Cell (x : Cell) : Prop := ArcCells S.G0 x
/-- cells(Γ_{i+1}) as stored. -/
abbrev Gamma1Cell (x : Cell) : Prop := ArcCells S.G1 x
/-- cells(Φ_i) as stored. -/
abbrev FosCell (x : Cell) : Prop := ArcCells S.fos x
/-- The stored Π domain. -/
abbrev PiDom (x : Cell) : Prop := ObsPi S.G0 S.G1 S.fos x
/-- The stored K2 domain. -/
abbrev K2Dom (x : Cell) : Prop := ObsK2 S.G0 S.G1 S.fos x
/-- The stored dom(N). -/
abbrev NDom (x : Cell) : Prop := ObsN S.G0 S.G1 S.fos x

end ObservableState

/-! ## The semantic projection's fields, by name -/

section Projection
variable (σ₀ : SymbolField) (i : Nat)

theorem storedProjection_G0 : (storedProjection σ₀ i).G0 = OnGamma (lapIter i σ₀) := rfl
theorem storedProjection_c0 : (storedProjection σ₀ i).c0 = visitCount (lapIter i σ₀) := rfl
theorem storedProjection_F0 : (storedProjection σ₀ i).F0 = Exchanged (lapIter i σ₀) := rfl
theorem storedProjection_att : (storedProjection σ₀ i).att = OnCompanion (lapIter i σ₀) := rfl
theorem storedProjection_G1 : (storedProjection σ₀ i).G1 = OnGamma (lapIter (i + 1) σ₀) := rfl
theorem storedProjection_c1 : (storedProjection σ₀ i).c1 = visitCount (lapIter (i + 1) σ₀) := rfl
theorem storedProjection_F1 : (storedProjection σ₀ i).F1 = Exchanged (lapIter (i + 1) σ₀) := rfl
theorem storedProjection_fos : (storedProjection σ₀ i).fos = OnCompanion (lapIter (i + 1) σ₀) := rfl
theorem storedProjection_N (x : Cell) (hx : NDomain σ₀ i x) :
    (storedProjection σ₀ i).N ⟨x, hx⟩ = visitedIter i σ₀ emptyVisited x := rfl
theorem storedProjection_π (x : Cell) (hx : PiDomain σ₀ i x) :
    (storedProjection σ₀ i).π ⟨x, hx⟩ = parity (lapIter i σ₀ x) := rfl

end Projection

/-! ## The realisation relation -/

/-- `S` realises the semantic projection at the return T_i of σ₀: each stored field equals the corresponding
field of `storedProjection σ₀ i`; the partial fields agree on their domains, which coincide
(`Realises.n_iff`, `Realises.pi_iff`). -/
structure Realises (S : ObservableState) (σ₀ : SymbolField) (i : Nat) : Prop where
  G0 : S.G0 = (storedProjection σ₀ i).G0
  c0 : S.c0 = (storedProjection σ₀ i).c0
  F0 : S.F0 = (storedProjection σ₀ i).F0
  att : S.att = (storedProjection σ₀ i).att
  G1 : S.G1 = (storedProjection σ₀ i).G1
  c1 : S.c1 = (storedProjection σ₀ i).c1
  F1 : S.F1 = (storedProjection σ₀ i).F1
  fos : S.fos = (storedProjection σ₀ i).fos
  N : ∀ (x : Cell) (hx : S.NDom x) (hx' : NDomain σ₀ i x),
    S.N ⟨x, hx⟩ = (storedProjection σ₀ i).N ⟨x, hx'⟩
  π : ∀ (x : Cell) (hx : S.PiDom x) (hx' : PiDomain σ₀ i x),
    S.π ⟨x, hx⟩ = (storedProjection σ₀ i).π ⟨x, hx'⟩

namespace Realises
variable {S : ObservableState} {σ₀ : SymbolField} {i : Nat}

theorem G0_iff (h : Realises S σ₀ i) (p : LatticeHalfEdge) : S.G0 p ↔ OnGamma (lapIter i σ₀) p := by
  rw [h.G0, storedProjection_G0]
theorem G1_iff (h : Realises S σ₀ i) (p : LatticeHalfEdge) : S.G1 p ↔ OnGamma (lapIter (i + 1) σ₀) p := by
  rw [h.G1, storedProjection_G1]
theorem F0_iff (h : Realises S σ₀ i) (x : Cell) : S.F0 x ↔ Exchanged (lapIter i σ₀) x := by
  rw [h.F0, storedProjection_F0]
theorem F1_iff (h : Realises S σ₀ i) (x : Cell) : S.F1 x ↔ Exchanged (lapIter (i + 1) σ₀) x := by
  rw [h.F1, storedProjection_F1]
theorem att_iff (h : Realises S σ₀ i) (p : LatticeHalfEdge) : S.att p ↔ OnCompanion (lapIter i σ₀) p := by
  rw [h.att, storedProjection_att]
theorem fos_iff (h : Realises S σ₀ i) (p : LatticeHalfEdge) : S.fos p ↔ OnCompanion (lapIter (i + 1) σ₀) p := by
  rw [h.fos, storedProjection_fos]
theorem c0_eq (h : Realises S σ₀ i) (x : Cell) : S.c0 x = visitCount (lapIter i σ₀) x := by
  rw [h.c0, storedProjection_c0]
theorem c1_eq (h : Realises S σ₀ i) (x : Cell) : S.c1 x = visitCount (lapIter (i + 1) σ₀) x := by
  rw [h.c1, storedProjection_c1]

/-- The stored cells(Γ_i) are the semantic ones. -/
theorem gamma0_iff (h : Realises S σ₀ i) (x : Cell) : S.Gamma0Cell x ↔ GammaCells σ₀ i x := by
  show (∃ s, S.G0 ⟨x, s⟩) ↔ ∃ s, OnGamma (lapIter i σ₀) ⟨x, s⟩
  rw [h.G0, storedProjection_G0]
theorem gamma1_iff (h : Realises S σ₀ i) (x : Cell) : S.Gamma1Cell x ↔ GammaCells σ₀ (i + 1) x := by
  show (∃ s, S.G1 ⟨x, s⟩) ↔ ∃ s, OnGamma (lapIter (i + 1) σ₀) ⟨x, s⟩
  rw [h.G1, storedProjection_G1]
theorem fosCell_iff (h : Realises S σ₀ i) (x : Cell) : S.FosCell x ↔ AttachedCells σ₀ (i + 1) x := by
  show (∃ s, S.fos ⟨x, s⟩) ↔ ∃ s, OnCompanion (lapIter (i + 1) σ₀) ⟨x, s⟩
  rw [h.fos, storedProjection_fos]
/-- The stored Π domain is the semantic Π_i. -/
theorem pi_iff (h : Realises S σ₀ i) (x : Cell) : S.PiDom x ↔ PiDomain σ₀ i x := by
  show (S.FosCell x ∧ ¬ S.Gamma0Cell x ∧ ¬ S.Gamma1Cell x) ↔
    (AttachedCells σ₀ (i + 1) x ∧ ¬ GammaCells σ₀ i x ∧ ¬ GammaCells σ₀ (i + 1) x)
  rw [h.fosCell_iff, h.gamma0_iff, h.gamma1_iff]
/-- The stored K2 domain is the semantic K2_i. -/
theorem k2_iff (h : Realises S σ₀ i) (x : Cell) : S.K2Dom x ↔ K2 σ₀ i x := by
  show (S.Gamma0Cell x ∨ S.Gamma1Cell x ∨ S.PiDom x) ↔
    (GammaCells σ₀ i x ∨ GammaCells σ₀ (i + 1) x ∨ PiDomain σ₀ i x)
  rw [h.gamma0_iff, h.gamma1_iff, h.pi_iff]
/-- The stored dom(N) is the semantic dom(N_i). -/
theorem n_iff (h : Realises S σ₀ i) (x : Cell) : S.NDom x ↔ NDomain σ₀ i x := by
  show (S.K2Dom x ∨ ∃ s, S.K2Dom (neighbour x s)) ↔ (K2 σ₀ i x ∨ ∃ s, K2 σ₀ i (neighbour x s))
  constructor
  · rintro (hk | ⟨s, hs⟩)
    · exact Or.inl ((h.k2_iff x).mp hk)
    · exact Or.inr ⟨s, (h.k2_iff _).mp hs⟩
  · rintro (hk | ⟨s, hs⟩)
    · exact Or.inl ((h.k2_iff x).mpr hk)
    · exact Or.inr ⟨s, (h.k2_iff _).mpr hs⟩

theorem N_eq (h : Realises S σ₀ i) (x : Cell) (hx : S.NDom x) : S.N ⟨x, hx⟩ = visitedIter i σ₀ emptyVisited x := by
  rw [h.N x hx ((h.n_iff x).mp hx), storedProjection_N]
theorem π_eq (h : Realises S σ₀ i) (x : Cell) (hx : S.PiDom x) : S.π ⟨x, hx⟩ = parity (lapIter i σ₀ x) := by
  rw [h.π x hx ((h.pi_iff x).mp hx), storedProjection_π]

end Realises

/-! ## The record of an actual return -/

/-- Π as derived from the projection's own arc sets is the semantic Π_i (definitional). -/
theorem obsPi_storedProjection (σ₀ : SymbolField) (i : Nat) (x : Cell) :
    ObsPi (storedProjection σ₀ i).G0 (storedProjection σ₀ i).G1 (storedProjection σ₀ i).fos x ↔
      PiDomain σ₀ i x := Iff.rfl
theorem obsN_storedProjection (σ₀ : SymbolField) (i : Nat) (x : Cell) :
    ObsN (storedProjection σ₀ i).G0 (storedProjection σ₀ i).G1 (storedProjection σ₀ i).fos x ↔
      NDomain σ₀ i x := Iff.rfl

/-- The observable record of the return T_i: the stored fields of the semantic projection, the partial fields
restricted to the domains derived from those fields. -/
noncomputable def observe (σ₀ : SymbolField) (i : Nat) : ObservableState where
  G0 := (storedProjection σ₀ i).G0
  c0 := (storedProjection σ₀ i).c0
  F0 := (storedProjection σ₀ i).F0
  att := (storedProjection σ₀ i).att
  G1 := (storedProjection σ₀ i).G1
  c1 := (storedProjection σ₀ i).c1
  F1 := (storedProjection σ₀ i).F1
  fos := (storedProjection σ₀ i).fos
  N := fun x => (storedProjection σ₀ i).N ⟨x.val, (obsN_storedProjection σ₀ i x.val).mp x.property⟩
  π := fun x => (storedProjection σ₀ i).π ⟨x.val, (obsPi_storedProjection σ₀ i x.val).mp x.property⟩

/-- The record of an actual return realises the semantic projection. -/
theorem observe_realises (σ₀ : SymbolField) (i : Nat) : Realises (observe σ₀ i) σ₀ i where
  G0 := rfl
  c0 := rfl
  F0 := rfl
  att := rfl
  G1 := rfl
  c1 := rfl
  F1 := rfl
  fos := rfl
  N := fun _ _ _ => rfl
  π := fun _ _ _ => rfl

/-- The observed record is the projection of the ACTUAL return state of a block-aligned start: the origin
curve, pass counts and exchange set of the actual symbols at T_i and at T_{i+1}, the companions and fossils of
those symbols, the actual visited set on dom(N), and the actual symbol parity on Π. -/
theorem observe_actual (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) :
    (observe σ₀ i).G0 = OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols ∧
    (observe σ₀ i).c0 = visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols ∧
    (observe σ₀ i).F0 = Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols ∧
    (observe σ₀ i).att = OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols ∧
    (observe σ₀ i).G1 = OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols ∧
    (observe σ₀ i).c1 = visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols ∧
    (observe σ₀ i).F1 = Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols ∧
    (observe σ₀ i).fos = OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols ∧
    (∀ (x : Cell) (hx : (observe σ₀ i).NDom x),
      (observe σ₀ i).N ⟨x, hx⟩ = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x) ∧
    (∀ (x : Cell) (hx : (observe σ₀ i).PiDom x),
      (observe σ₀ i).π ⟨x, hx⟩ = parity ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols x)) := by
  rw [W_returnTime_symbols σ₀ hb i, W_returnTime_symbols σ₀ hb (i + 1), W_returnTime_visited σ₀ hb i]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## State-only parity recovery -/

/-- The exchange indicator of a singly passed cell: `[c = 1 ∧ x ∈ F]`. -/
noncomputable def oddMark (c : Nat) (F : Prop) : Parity := if c = 1 ∧ F then 1 else 0

/-- The frozen validator's indicator `[c = 1 ∧ x ∉ F]`. -/
noncomputable def freshMark (c : Nat) (F : Prop) : Parity := if c = 1 ∧ ¬ F then 1 else 0

/-- σ_i mod 2 from the record on K2: on cells(Γ_i) from c0, F0; on cells(Γ_{i+1}) off Γ_i from c1, F1; on Π
from the stored π; `none` elsewhere. The branch tests read the record's own arc sets only. -/
noncomputable def recoverParity0 (S : ObservableState) (x : Cell) : Option Parity :=
  if S.Gamma0Cell x then some (oddMark (S.c0 x) (S.F0 x))
  else if S.Gamma1Cell x then some (oddMark (S.c1 x) (S.F1 x))
  else if h : S.PiDom x then some (S.π ⟨x, h⟩) else none

/-- σ_{i+2} mod 2 from the record on K2 in the frozen validator's priority: on cells(Γ_{i+1}) `[c1 = 1 ∧
x ∉ F1]`; on cells(Γ_i) off Γ_{i+1} `[c0 = 1 ∧ x ∉ F0]`; on Π the stored π; `none` elsewhere. -/
noncomputable def recoverParity2 (S : ObservableState) (x : Cell) : Option Parity :=
  if S.Gamma1Cell x then some (freshMark (S.c1 x) (S.F1 x))
  else if S.Gamma0Cell x then some (freshMark (S.c0 x) (S.F0 x))
  else if h : S.PiDom x then some (S.π ⟨x, h⟩) else none

theorem recoverParity0_none (S : ObservableState) (x : Cell) (hx : ¬ S.K2Dom x) :
    recoverParity0 S x = none := by
  have h0 : ¬ S.Gamma0Cell x := fun h => hx (Or.inl h)
  have h1 : ¬ S.Gamma1Cell x := fun h => hx (Or.inr (Or.inl h))
  have hp : ¬ S.PiDom x := fun h => hx (Or.inr (Or.inr h))
  unfold recoverParity0
  simp only [h0, h1, hp, ↓reduceIte, ↓reduceDIte]

theorem recoverParity2_none (S : ObservableState) (x : Cell) (hx : ¬ S.K2Dom x) :
    recoverParity2 S x = none := by
  have h0 : ¬ S.Gamma0Cell x := fun h => hx (Or.inl h)
  have h1 : ¬ S.Gamma1Cell x := fun h => hx (Or.inr (Or.inl h))
  have hp : ¬ S.PiDom x := fun h => hx (Or.inr (Or.inr h))
  unfold recoverParity2
  simp only [h0, h1, hp, ↓reduceIte, ↓reduceDIte]

/-- On an origin-curve cell the symbol parity is the odd mark (H1 for the doubly passed case). -/
theorem parity_eq_oddMark (σ : SymbolField) (h1 : H1 σ) (x : Cell) (hx : GammaCell σ x) :
    parity (σ x) = oddMark (visitCount σ x) (Exchanged σ x) := by
  rw [parity_on_gamma σ h1 x hx]
  unfold oddMark
  by_cases hc : visitCount σ x = 1
  · by_cases he : Exchanged σ x
    · simp only [hc, he, ↓reduceIte, and_self]
    · simp only [hc, he, ↓reduceIte, and_false]
  · simp only [hc, ↓reduceIte, false_and]

/-- After the lap, the parity of an origin-curve cell is the fresh mark: singly passed and not exchanged
(the exact increment (T2) with H1). -/
theorem parity_lap_eq_freshMark (σ : SymbolField) (h1 : H1 σ) (x : Cell) (hx : GammaCell σ x) :
    parity (lapSymbols σ x) = freshMark (visitCount σ x) (Exchanged σ x) := by
  have hpos := (gammaCell_iff σ x).mp hx
  unfold lapSymbols freshMark
  rw [parity_add, parity_on_gamma σ h1 x hx]
  rcases visitCount_cases σ x with h | h | h
  · omega
  · rw [h, parity_increment_one]
    by_cases he : Exchanged σ x
    · simp only [he, ↓reduceIte, not_true_eq_false, and_false]
      decide
    · simp only [he, ↓reduceIte, not_false_eq_true, and_true]
      decide
  · rw [h, parity_increment_two]
    simp only [show ¬ (2 : Nat) = 1 by decide, ↓reduceIte, false_and]
    decide

theorem lapIter_one (σ : SymbolField) : lapIter 1 σ = lapSymbols σ := rfl
theorem lapIter_two (σ : SymbolField) : lapIter 2 σ = lapSymbols (lapSymbols σ) := rfl

/-- **State-only recovery of σ_i mod 2** on K2, for every realising block-aligned return. -/
theorem recoverParity0_correct (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (S : ObservableState)
    (hS : Realises S σ₀ i) (x : Cell) (hx : S.K2Dom x) :
    recoverParity0 S x = some (parity (lapIter i σ₀ x)) := by
  unfold recoverParity0
  by_cases h0 : S.Gamma0Cell x
  · simp only [h0, ↓reduceIte]
    rw [hS.c0_eq, hS.F0_iff, parity_eq_oddMark _ (stageH1 σ₀ hb i) x ((hS.gamma0_iff x).mp h0)]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : S.Gamma1Cell x
    · simp only [h1, ↓reduceIte]
      have hu : Untouched (lapIter i σ₀) x :=
        (not_gammaCell_iff _ x).mp (fun hg => h0 ((hS.gamma0_iff x).mpr hg))
      have hs : lapIter (i + 1) σ₀ x = lapIter i σ₀ x := by
        rw [lapIter_succ']
        exact untouched_symbol hu
      rw [hS.c1_eq, hS.F1_iff, ← hs,
        parity_eq_oddMark _ (stageH1 σ₀ hb (i + 1)) x ((hS.gamma1_iff x).mp h1)]
    · simp only [h1, ↓reduceIte]
      have hp : S.PiDom x := by
        rcases hx with h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · exact h
      simp only [hp, ↓reduceDIte]
      rw [hS.π_eq x hp]

/-- **State-only recovery of σ_{i+2} mod 2** on K2 in the validator's priority, for every realising
block-aligned return: on Γ_{i+1} by (T2) at lap i+1 with H1 there; on Γ_i off Γ_{i+1} by (T2) at lap i with
H1 there and the untouched lap i+1; on Π by the two untouched laps. -/
theorem recoverParity2_correct (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (S : ObservableState)
    (hS : Realises S σ₀ i) (x : Cell) (hx : S.K2Dom x) :
    recoverParity2 S x = some (parity (lapIter (i + 2) σ₀ x)) := by
  have e2 : lapIter (i + 2) σ₀ = lapSymbols (lapIter (i + 1) σ₀) := lapIter_succ' (i + 1) σ₀
  have e1 : lapIter (i + 1) σ₀ = lapSymbols (lapIter i σ₀) := lapIter_succ' i σ₀
  unfold recoverParity2
  by_cases h1 : S.Gamma1Cell x
  · simp only [h1, ↓reduceIte]
    rw [hS.c1_eq, hS.F1_iff, e2,
      parity_lap_eq_freshMark _ (stageH1 σ₀ hb (i + 1)) x ((hS.gamma1_iff x).mp h1)]
  · simp only [h1, ↓reduceIte]
    have hu1 : Untouched (lapIter (i + 1) σ₀) x :=
      (not_gammaCell_iff _ x).mp (fun hg => h1 ((hS.gamma1_iff x).mpr hg))
    have hs1 : lapIter (i + 2) σ₀ x = lapIter (i + 1) σ₀ x := by
      rw [e2]
      exact untouched_symbol hu1
    by_cases h0 : S.Gamma0Cell x
    · simp only [h0, ↓reduceIte]
      rw [hS.c0_eq, hS.F0_iff, hs1, e1,
        parity_lap_eq_freshMark _ (stageH1 σ₀ hb i) x ((hS.gamma0_iff x).mp h0)]
    · simp only [h0, ↓reduceIte]
      have hp : S.PiDom x := by
        rcases hx with h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · exact h
      simp only [hp, ↓reduceDIte]
      have hu0 : Untouched (lapIter i σ₀) x :=
        (not_gammaCell_iff _ x).mp (fun hg => h0 ((hS.gamma0_iff x).mpr hg))
      have hs0 : lapIter (i + 1) σ₀ x = lapIter i σ₀ x := by
        rw [e1]
        exact untouched_symbol hu0
      rw [hS.π_eq x hp, hs1, hs0]

/-- **Overlap reconciliation.** On a cell of both origin curves the Γ_{i+1} description of σ_{i+2} mod 2
equals the Γ_i description of σ_{i+1} mod 2 plus the parity of the lap-(i+1) pass count: the two stored
descriptions are the same quantity through (T2), which is why the Γ_i formula applies only off Γ_{i+1}. -/
theorem overlap_reconciled (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (x : Cell)
    (h0 : GammaCells σ₀ i x) (h1 : GammaCells σ₀ (i + 1) x) :
    freshMark (passCount σ₀ (i + 1) x) (ExchangeSet σ₀ (i + 1) x) =
      freshMark (passCount σ₀ i x) (ExchangeSet σ₀ i x) + parity (increment (passCount σ₀ (i + 1) x)) := by
  have e1 : lapIter (i + 1) σ₀ = lapSymbols (lapIter i σ₀) := lapIter_succ' i σ₀
  unfold passCount ExchangeSet
  rw [← parity_lap_eq_freshMark _ (stageH1 σ₀ hb (i + 1)) x h1,
    ← parity_lap_eq_freshMark _ (stageH1 σ₀ hb i) x h0, ← e1]
  unfold lapSymbols
  rw [parity_add]

/-- **Extensionality.** Two actual block-aligned returns realising the same record receive the same parities
σ_i mod 2 and σ_{i+2} mod 2 on the record's K2 domain. -/
theorem parity_ext (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀') (i i' : Nat)
    (S : ObservableState) (hS : Realises S σ₀ i) (hS' : Realises S σ₀' i') (x : Cell) (hx : S.K2Dom x) :
    parity (lapIter i σ₀ x) = parity (lapIter i' σ₀' x) ∧
      parity (lapIter (i + 2) σ₀ x) = parity (lapIter (i' + 2) σ₀' x) := by
  constructor
  · exact Option.some.inj ((recoverParity0_correct σ₀ hb i S hS x hx).symm.trans
      (recoverParity0_correct σ₀' hb' i' S hS' x hx))
  · exact Option.some.inj ((recoverParity2_correct σ₀ hb i S hS x hx).symm.trans
      (recoverParity2_correct σ₀' hb' i' S hS' x hx))

end TurmiteLean.Parity
