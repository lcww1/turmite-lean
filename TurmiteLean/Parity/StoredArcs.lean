import TurmiteLean.Parity.Observable

/-!
# Faithful stored-arc geometry and the K1 rotor recovery

The frozen validator stores an arc as a (cell, corner) pair (`m6_transport_validate.py` line 153,
`arcs_of(cell) = [(cell, k) for k in cut_corners(cell, rotor)]`). `StoredArc` is that representation: a
cell and the corner its quarter-arc turns about, with the arc's two sides (`cornerHasSide`) and its tile
(`cornerTile`); with the checkerboard colour the tile gives the rotor through the EXISTING convention
`Tile.ofRotor` (`rotorOfTile` is its inverse, `rotorOfTile_tiling`). `arcsOf T P` registers the arcs of a
tiling's tiles through the half-edges of a set P; `arcHalfEdges` erases a collection to half-edge membership,
and `arcHalfEdges_arcsOf` proves the erasure of the registered arcs of a mate-closed set is the set.

`StoredArcState` is the refinement of `ObservableState`: the four curve fields are arc collections
(arcs0 = the arcs of Γ_i and arcsAtt = the arcs of A_i, both in the T_i tiling; arcs1 = the arcs of
Γ_{i+1} and arcsFos = the arcs of Φ_i, both in the T_{i+1} tiling); c0, F0, c1, F1, N, π are as before, the
partial fields on the domains derived from the ERASED arcs. `StoredArcState.erase` is the correspondence to
the observable record; `RealisesArcs` identifies the stored arcs with the registered arcs of the actual stage
tilings (and the other fields with the stage data) — it assumes nothing about decoders;
`RealisesArcs.erase_realises` proves the erasure of a realising refined record realises the observable record,
so every parity and anchor theorem remains available; `observeArcs σ₀ i` is the refined record of the actual
return (`observeArcs_actual`). The type and every decoder below take no σ₀, return index, history, tiling or
label; there is no rotor field — the rotor is recovered from the arcs.

K1: the material M = cells(arcs0) ∪ cells(arcsAtt) ∪ cells(arcs1) ∪ cells(arcsFos) is derived from the record
(`Material`, equal to cells(G0) ∪ cells(att) ∪ cells(G1) ∪ cells(fos) of the erasure, `material_iff_cells`);
`tileFrom A x` answers the tile of a registered arc at x (classically chosen; `tileFrom_eq` shows a locally
consistent collection answers its common tile, `arcsOf_consistent` that registered arcs of one tiling at one
cell agree — cells carrying both arcs included); `recoverTile` follows the manuscript's precedence (G0, att —
current tiling — then G1, fos with the time reconciliation), `recoverRotor` adds the colour, `recoverRotor1`
and `recoverRotor2` flip on F0 and then F1 ((T1)); all return `none` off M. For every realising block-aligned
return the recovered tile and rotor are the T_i ones throughout M (`recoverTile_eq`, `recoverRotor_eq`),
the next two stages are the T_{i+1} and T_{i+2} rotors (`recoverRotor1_eq`, `recoverRotor2_eq`;
`recoverRotor_actual` states all three against the actual return states), the overlaps are reconciled
(`arcs0_att_overlap`, `arcs1_fos_overlap`, `next_candidate_reconciled` — the next-time candidate on a cell
of Γ_i is the current tile switched exactly on F0), and `rotor_ext` is the extensionality. M, K2 and dom(N)
are distinct definitions; `k2_subset_material` is the one inclusion used later.

Classical decisions: `tileFrom` chooses a registered corner with `Classical.choose`; the `if` tests on the
record's propositions use classical decidability. These are mathematical state-only functions, not
executable code.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Corners: the local arcs of a tile -/

/-- The tile whose quarter-arcs turn about a corner. -/
def cornerTile : Corner → Tile
  | .northEast | .southWest => .neSw
  | .northWest | .southEast => .nwSe

/-- The two sides joined by the arc at a corner. -/
def cornerHasSide : Corner → Side → Bool
  | .northEast, .north | .northEast, .east => true
  | .southEast, .south | .southEast, .east => true
  | .southWest, .south | .southWest, .west => true
  | .northWest, .north | .northWest, .west => true
  | _, _ => false

theorem corner_tile (t : Tile) (s : Side) : cornerTile (t.corner s) = t := by
  cases t <;> cases s <;> rfl

theorem corner_hasSide_self (t : Tile) (s : Side) : cornerHasSide (t.corner s) s = true := by
  cases t <;> cases s <;> rfl

/-- The sides of the arc of `t` through `s` are `s` and its mate. -/
theorem hasSide_corner_iff (t : Tile) (s s' : Side) :
    cornerHasSide (t.corner s) s' = true ↔ s' = s ∨ s' = t.mate s := by
  cases t <;> cases s <;> cases s' <;> decide

/-- A corner determines the pairing: it is the corner of its own tile's arc through either of its sides. -/
theorem corner_of_hasSide (c : Corner) (s : Side) (h : cornerHasSide c s = true) : (cornerTile c).corner s = c := by
  cases c <;> cases s <;> revert h <;> decide

theorem corner_exists_side (c : Corner) : ∃ s, cornerHasSide c s = true := by
  cases c
  · exact ⟨Side.north, rfl⟩
  · exact ⟨Side.south, rfl⟩
  · exact ⟨Side.south, rfl⟩
  · exact ⟨Side.north, rfl⟩

/-- The rotor whose checkerboard-twisted tile at a cell of the given colour is `t`: the inverse of the
existing `Tile.ofRotor`. -/
def rotorOfTile (odd : Bool) : Tile → Rotor
  | .neSw => if odd then .right else .left
  | .nwSe => if odd then .left else .right

theorem ofRotor_rotorOfTile (odd : Bool) (t : Tile) : Tile.ofRotor odd (rotorOfTile odd t) = t := by
  cases odd <;> cases t <;> rfl

theorem rotorOfTile_ofRotor (odd : Bool) (r : Rotor) : rotorOfTile odd (Tile.ofRotor odd r) = r := by
  cases odd <;> cases r <;> rfl

/-- The colour and the tile of a cell recover the rotor of its symbol. -/
theorem rotorOfTile_tiling (σ : SymbolField) (x : Cell) :
    rotorOfTile (oddColour x) (tiling σ x) = rotorOf (σ x) := by
  rw [tiling_apply, rotorOfTile_ofRotor]

theorem rotorOfTile_switch (odd : Bool) (t : Tile) :
    rotorOfTile odd t.switch = Tile.switchRotor (rotorOfTile odd t) := by
  cases odd <;> cases t <;> rfl

/-- (T1) for rotors: the lap switches the rotor exactly on the exchanged cells. -/
theorem rotorOf_lapSymbols (σ : SymbolField) (x : Cell) :
    rotorOf (lapSymbols σ x) =
      if Exchanged σ x then Tile.switchRotor (rotorOf (σ x)) else rotorOf (σ x) := by
  by_cases h : Exchanged σ x
  · simp only [h, ↓reduceIte]
    exact (rotor_ne_iff_switch _ _).mp h
  · simp only [h, ↓reduceIte]
    exact Classical.byContradiction (fun hne => h hne)

/-! ## Stored arcs and their erasure -/

/-- A local stored arc: a cell and the corner its quarter-arc turns about (the frozen validator's
`(cell, corner)`). -/
structure StoredArc where
  cell : Cell
  corner : Corner

namespace StoredArc

/-- The tile the arc belongs to. -/
def tile (a : StoredArc) : Tile := cornerTile a.corner

/-- The half-edges of the arc: its two sides at its cell. -/
def has (a : StoredArc) (p : LatticeHalfEdge) : Prop := p.cell = a.cell ∧ cornerHasSide a.corner p.side = true

end StoredArc

/-- A collection of stored arcs. -/
abbrev ArcSet := StoredArc → Prop

/-- The registered arcs of a half-edge set in a tiling: the arcs of the tiling's tiles through the
half-edges of the set. -/
def arcsOf (T : Configuration) (P : LatticeHalfEdge → Prop) : ArcSet :=
  fun a => ∃ s, P ⟨a.cell, s⟩ ∧ a.corner = (T a.cell).corner s

/-- Erasure of an arc collection to half-edge membership. -/
def arcHalfEdges (A : ArcSet) (p : LatticeHalfEdge) : Prop := ∃ a, A a ∧ a.has p

/-- The cells carrying a registered arc of the collection. -/
def HasArc (A : ArcSet) (x : Cell) : Prop := ∃ c, A ⟨x, c⟩

/-- A half-edge set closed under the mate of a tiling: both half-edges of each arc or neither. -/
def MateClosed (T : Configuration) (P : LatticeHalfEdge → Prop) : Prop :=
  ∀ x s, P ⟨x, (T x).mate s⟩ ↔ P ⟨x, s⟩

theorem onGamma_mateClosed (σ : SymbolField) : MateClosed (tiling σ) (OnGamma σ) :=
  fun x s => onGamma_mate σ x s

theorem onCompanion_mateClosed (σ : SymbolField) : MateClosed (tiling σ) (OnCompanion σ) :=
  fun x s => onCompanion_mate σ x s

/-- The erasure of the registered arcs of a mate-closed set is the set. -/
theorem arcHalfEdges_arcsOf (T : Configuration) (P : LatticeHalfEdge → Prop) (hP : MateClosed T P)
    (p : LatticeHalfEdge) : arcHalfEdges (arcsOf T P) p ↔ P p := by
  obtain ⟨x, s'⟩ := p
  constructor
  · rintro ⟨⟨ac, cc⟩, ⟨s, hs, hc⟩, hcell, hside⟩
    simp only at hs hc hcell hside
    subst hcell
    rw [hc] at hside
    rcases (hasSide_corner_iff (T x) s s').mp hside with h | h
    · rw [h]
      exact hs
    · rw [h]
      exact (hP x s).mpr hs
  · intro h
    exact ⟨⟨x, (T x).corner s'⟩, ⟨s', h, rfl⟩, rfl, corner_hasSide_self (T x) s'⟩

theorem hasArc_arcsOf_iff (T : Configuration) (P : LatticeHalfEdge → Prop) (x : Cell) :
    HasArc (arcsOf T P) x ↔ ∃ s, P ⟨x, s⟩ := by
  constructor
  · rintro ⟨c, s, hs, _⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨(T x).corner s, s, hs, rfl⟩

/-- A cell carries a registered arc iff it carries a half-edge of the erasure. -/
theorem hasArc_iff_arcCells (A : ArcSet) (x : Cell) : HasArc A x ↔ ArcCells (arcHalfEdges A) x := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨s, hs⟩ := corner_exists_side c
    exact ⟨s, ⟨x, c⟩, hc, rfl, hs⟩
  · rintro ⟨s, ⟨ac, cc⟩, ha, hcell, _⟩
    simp only at hcell
    subst hcell
    exact ⟨cc, ha⟩

/-- A registered arc determines its tile: the tile of the tiling at its cell. -/
theorem arc_tile (T : Configuration) (P : LatticeHalfEdge → Prop) (x : Cell) (c : Corner)
    (h : arcsOf T P ⟨x, c⟩) : cornerTile c = T x := by
  obtain ⟨s, _, hc⟩ := h
  simp only at hc
  rw [hc]
  exact corner_tile (T x) s

/-- Registered arcs of one tiling at one cell have the same tile (cells carrying both arcs included). -/
theorem arcsOf_consistent (T : Configuration) (P : LatticeHalfEdge → Prop) (x : Cell) (c c' : Corner)
    (h : arcsOf T P ⟨x, c⟩) (h' : arcsOf T P ⟨x, c'⟩) : cornerTile c = cornerTile c' := by
  rw [arc_tile T P x c h, arc_tile T P x c' h']

/-- A registered arc of the tiling of σ determines, with the checkerboard colour, the rotor of σ at its
cell. -/
theorem arc_rotor (σ : SymbolField) (P : LatticeHalfEdge → Prop) (x : Cell) (c : Corner)
    (h : arcsOf (tiling σ) P ⟨x, c⟩) : rotorOfTile (oddColour x) (cornerTile c) = rotorOf (σ x) := by
  rw [arc_tile _ P x c h, rotorOfTile_tiling]

/-! ## The tile answered by an arc collection -/

/-- The tile at `x` according to an arc collection: the tile of a registered arc at `x`, classically
chosen; `none` when none is registered. -/
noncomputable def tileFrom (A : ArcSet) (x : Cell) : Option Tile :=
  if h : HasArc A x then some (cornerTile (Classical.choose h)) else none

theorem tileFrom_none (A : ArcSet) (x : Cell) (h : ¬ HasArc A x) : tileFrom A x = none := by
  simp only [tileFrom, h, ↓reduceDIte]

theorem tileFrom_isSome (A : ArcSet) (x : Cell) (h : HasArc A x) : (tileFrom A x).isSome = true := by
  simp only [tileFrom, h, ↓reduceDIte, Option.isSome_some]

/-- A locally consistent collection answers its common tile, whichever arc is chosen. -/
theorem tileFrom_eq (A : ArcSet) (x : Cell) (c : Corner) (hc : A ⟨x, c⟩)
    (hcons : ∀ c', A ⟨x, c'⟩ → cornerTile c' = cornerTile c) : tileFrom A x = some (cornerTile c) := by
  have h : HasArc A x := ⟨c, hc⟩
  simp only [tileFrom, h, ↓reduceDIte]
  rw [hcons _ (Classical.choose_spec h)]

/-- The registered arcs of a tiling answer the tiling. -/
theorem tileFrom_arcsOf (T : Configuration) (P : LatticeHalfEdge → Prop) (x : Cell) :
    tileFrom (arcsOf T P) x = if HasArc (arcsOf T P) x then some (T x) else none := by
  by_cases h : HasArc (arcsOf T P) x
  · simp only [h, ↓reduceIte]
    obtain ⟨c, hc⟩ := h
    rw [tileFrom_eq _ x c hc (fun c' hc' => by rw [arc_tile T P x c' hc', arc_tile T P x c hc]),
      arc_tile T P x c hc]
  · simp only [h, ↓reduceIte]
    exact tileFrom_none _ x h

/-! ## The refined record -/

/-- M6's stored state with its four curve fields as the registered (cell, corner) arcs — arcs0, arcsAtt in
the T_i tiling; arcs1, arcsFos in the T_{i+1} tiling — and the other fields as in `ObservableState`, the
partial fields on the domains derived from the erased arcs. No rotor field; no start, history or label. -/
structure StoredArcState where
  arcs0 : ArcSet
  c0 : Cell → Nat
  F0 : Cell → Prop
  arcsAtt : ArcSet
  arcs1 : ArcSet
  c1 : Cell → Nat
  F1 : Cell → Prop
  arcsFos : ArcSet
  N : {x : Cell // ObsN (arcHalfEdges arcs0) (arcHalfEdges arcs1) (arcHalfEdges arcsFos) x} → Bool
  π : {x : Cell // ObsPi (arcHalfEdges arcs0) (arcHalfEdges arcs1) (arcHalfEdges arcsFos) x} → Parity

namespace StoredArcState
variable (R : StoredArcState)

/-- Erasure to the observable record: each arc collection becomes half-edge membership; the other fields
are carried over. -/
def erase : ObservableState where
  G0 := arcHalfEdges R.arcs0
  c0 := R.c0
  F0 := R.F0
  att := arcHalfEdges R.arcsAtt
  G1 := arcHalfEdges R.arcs1
  c1 := R.c1
  F1 := R.F1
  fos := arcHalfEdges R.arcsFos
  N := R.N
  π := R.π

/-- The material M = cells(arcs0) ∪ cells(arcsAtt) ∪ cells(arcs1) ∪ cells(arcsFos), from the record. -/
def Material (x : Cell) : Prop :=
  HasArc R.arcs0 x ∨ HasArc R.arcsAtt x ∨ HasArc R.arcs1 x ∨ HasArc R.arcsFos x

/-- The material is cells(G0) ∪ cells(att) ∪ cells(G1) ∪ cells(fos) of the erasure. -/
theorem material_iff_cells (x : Cell) :
    R.Material x ↔ R.erase.Gamma0Cell x ∨ ArcCells R.erase.att x ∨ R.erase.Gamma1Cell x ∨
      R.erase.FosCell x := by
  unfold Material
  rw [hasArc_iff_arcCells, hasArc_iff_arcCells, hasArc_iff_arcCells, hasArc_iff_arcCells]
  exact Iff.rfl

/-- K2 of the erasure lies inside the material (dom(N) does not: it adds the 4-neighbours). -/
theorem k2_subset_material (x : Cell) (h : R.erase.K2Dom x) : R.Material x := by
  rw [material_iff_cells]
  rcases h with h | h | ⟨h, _, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- K1 tile recovery by the manuscript's precedence: a Γ_i arc, else an A_i arc (both current-tiling
arcs), else a Γ_{i+1} arc, else a Φ_i arc (next-tiling arcs, reconciled by untouchedness off Γ_i);
`none` off the material. -/
noncomputable def recoverTile (x : Cell) : Option Tile :=
  if HasArc R.arcs0 x then tileFrom R.arcs0 x
  else if HasArc R.arcsAtt x then tileFrom R.arcsAtt x
  else if HasArc R.arcs1 x then tileFrom R.arcs1 x
  else if HasArc R.arcsFos x then tileFrom R.arcsFos x
  else none

/-- The T_i rotor on the material: the recovered tile with the checkerboard colour. -/
noncomputable def recoverRotor (x : Cell) : Option Rotor :=
  (R.recoverTile x).map (rotorOfTile (oddColour x))

/-- The T_{i+1} rotor on the material: flipped on F0 ((T1)). -/
noncomputable def recoverRotor1 (x : Cell) : Option Rotor :=
  (R.recoverRotor x).map (fun r => if R.F0 x then Tile.switchRotor r else r)

/-- The T_{i+2} rotor on the material: flipped on F0, then on F1. -/
noncomputable def recoverRotor2 (x : Cell) : Option Rotor :=
  (R.recoverRotor1 x).map (fun r => if R.F1 x then Tile.switchRotor r else r)

theorem recoverTile_none (x : Cell) (h : ¬ R.Material x) : R.recoverTile x = none := by
  have h0 : ¬ HasArc R.arcs0 x := fun hh => h (Or.inl hh)
  have hA : ¬ HasArc R.arcsAtt x := fun hh => h (Or.inr (Or.inl hh))
  have h1 : ¬ HasArc R.arcs1 x := fun hh => h (Or.inr (Or.inr (Or.inl hh)))
  have hF : ¬ HasArc R.arcsFos x := fun hh => h (Or.inr (Or.inr (Or.inr hh)))
  simp only [recoverTile, h0, hA, h1, hF, ↓reduceIte]

theorem recoverTile_isSome (x : Cell) (h : R.Material x) : (R.recoverTile x).isSome = true := by
  unfold recoverTile
  by_cases h0 : HasArc R.arcs0 x
  · simp only [h0, ↓reduceIte]
    exact tileFrom_isSome _ x h0
  · simp only [h0, ↓reduceIte]
    by_cases hA : HasArc R.arcsAtt x
    · simp only [hA, ↓reduceIte]
      exact tileFrom_isSome _ x hA
    · simp only [hA, ↓reduceIte]
      by_cases h1 : HasArc R.arcs1 x
      · simp only [h1, ↓reduceIte]
        exact tileFrom_isSome _ x h1
      · simp only [h1, ↓reduceIte]
        have hF : HasArc R.arcsFos x := by
          rcases h with h | h | h | h
          · exact absurd h h0
          · exact absurd h hA
          · exact absurd h h1
          · exact h
        simp only [hF, ↓reduceIte]
        exact tileFrom_isSome _ x hF

theorem recoverRotor_none (x : Cell) (h : ¬ R.Material x) : R.recoverRotor x = none := by
  unfold recoverRotor
  rw [R.recoverTile_none x h]
  rfl

theorem recoverRotor1_none (x : Cell) (h : ¬ R.Material x) : R.recoverRotor1 x = none := by
  unfold recoverRotor1
  rw [R.recoverRotor_none x h]
  rfl

theorem recoverRotor2_none (x : Cell) (h : ¬ R.Material x) : R.recoverRotor2 x = none := by
  unfold recoverRotor2
  rw [R.recoverRotor1_none x h]
  rfl

end StoredArcState

/-! ## Realisation by the registered arcs of the actual return -/

/-- `R` realises the return T_i of σ₀: arcs0 and arcsAtt are the registered arcs of Γ_i and of the lap-i
companions in the T_i tiling; arcs1 and arcsFos those of Γ_{i+1} and of the lap-(i+1) fossils in the
T_{i+1} tiling; c0, F0, c1, F1 the stage counts and exchange sets; N the visited set at T_i on dom(N); π the
symbol parity at T_i on Π. The relation identifies stored data only. -/
structure RealisesArcs (R : StoredArcState) (σ₀ : SymbolField) (i : Nat) : Prop where
  arcs0 : R.arcs0 = arcsOf (tiling (lapIter i σ₀)) (OnGamma (lapIter i σ₀))
  arcsAtt : R.arcsAtt = arcsOf (tiling (lapIter i σ₀)) (OnCompanion (lapIter i σ₀))
  arcs1 : R.arcs1 = arcsOf (tiling (lapIter (i + 1) σ₀)) (OnGamma (lapIter (i + 1) σ₀))
  arcsFos : R.arcsFos = arcsOf (tiling (lapIter (i + 1) σ₀)) (OnCompanion (lapIter (i + 1) σ₀))
  c0 : R.c0 = visitCount (lapIter i σ₀)
  F0 : R.F0 = Exchanged (lapIter i σ₀)
  c1 : R.c1 = visitCount (lapIter (i + 1) σ₀)
  F1 : R.F1 = Exchanged (lapIter (i + 1) σ₀)
  N : ∀ (x : Cell) (hx : R.erase.NDom x), R.N ⟨x, hx⟩ = visitedIter i σ₀ emptyVisited x
  π : ∀ (x : Cell) (hx : R.erase.PiDom x), R.π ⟨x, hx⟩ = parity (lapIter i σ₀ x)

namespace RealisesArcs
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- The erasure of a realising refined record realises the observable record: every parity-recovery and
anchor theorem applies to it. -/
theorem erase_realises (h : RealisesArcs R σ₀ i) : Realises R.erase σ₀ i where
  G0 := by
    funext p
    exact propext (by
      show arcHalfEdges R.arcs0 p ↔ OnGamma (lapIter i σ₀) p
      rw [h.arcs0]
      exact arcHalfEdges_arcsOf _ _ (onGamma_mateClosed _) p)
  c0 := h.c0
  F0 := h.F0
  att := by
    funext p
    exact propext (by
      show arcHalfEdges R.arcsAtt p ↔ OnCompanion (lapIter i σ₀) p
      rw [h.arcsAtt]
      exact arcHalfEdges_arcsOf _ _ (onCompanion_mateClosed _) p)
  G1 := by
    funext p
    exact propext (by
      show arcHalfEdges R.arcs1 p ↔ OnGamma (lapIter (i + 1) σ₀) p
      rw [h.arcs1]
      exact arcHalfEdges_arcsOf _ _ (onGamma_mateClosed _) p)
  c1 := h.c1
  F1 := h.F1
  fos := by
    funext p
    exact propext (by
      show arcHalfEdges R.arcsFos p ↔ OnCompanion (lapIter (i + 1) σ₀) p
      rw [h.arcsFos]
      exact arcHalfEdges_arcsOf _ _ (onCompanion_mateClosed _) p)
  N := fun x hx _ => h.N x hx
  π := fun x hx _ => h.π x hx

/-- The material of a realising record is M_i = cells(Γ_i) ∪ cells(A_i) ∪ cells(Γ_{i+1}) ∪ cells(Φ_i). -/
theorem material_iff (h : RealisesArcs R σ₀ i) (x : Cell) :
    R.Material x ↔
      GammaCells σ₀ i x ∨ AttachedCells σ₀ i x ∨ GammaCells σ₀ (i + 1) x ∨ AttachedCells σ₀ (i + 1) x := by
  unfold StoredArcState.Material
  rw [h.arcs0, h.arcsAtt, h.arcs1, h.arcsFos, hasArc_arcsOf_iff, hasArc_arcsOf_iff, hasArc_arcsOf_iff,
    hasArc_arcsOf_iff]
  exact Iff.rfl

theorem hasArc0_iff (h : RealisesArcs R σ₀ i) (x : Cell) : HasArc R.arcs0 x ↔ GammaCells σ₀ i x := by
  rw [h.arcs0, hasArc_arcsOf_iff]
  exact Iff.rfl
theorem hasArcAtt_iff (h : RealisesArcs R σ₀ i) (x : Cell) :
    HasArc R.arcsAtt x ↔ AttachedCells σ₀ i x := by
  rw [h.arcsAtt, hasArc_arcsOf_iff]
  exact Iff.rfl
theorem hasArc1_iff (h : RealisesArcs R σ₀ i) (x : Cell) :
    HasArc R.arcs1 x ↔ GammaCells σ₀ (i + 1) x := by
  rw [h.arcs1, hasArc_arcsOf_iff]
  exact Iff.rfl
theorem hasArcFos_iff (h : RealisesArcs R σ₀ i) (x : Cell) :
    HasArc R.arcsFos x ↔ AttachedCells σ₀ (i + 1) x := by
  rw [h.arcsFos, hasArc_arcsOf_iff]
  exact Iff.rfl

/-- A cell off Γ_i keeps its tile through lap i. -/
theorem tile_next_of_not_gamma (h : RealisesArcs R σ₀ i) (x : Cell) (hx : ¬ HasArc R.arcs0 x) :
    tiling (lapIter (i + 1) σ₀) x = tiling (lapIter i σ₀) x := by
  have hu : Untouched (lapIter i σ₀) x :=
    (not_gammaCell_iff _ x).mp (fun hg => hx ((h.hasArc0_iff x).mpr hg))
  rw [lapIter_succ']
  exact untouched_tile hu

/-- **K1, the tile.** On the material the recovered tile is the T_i tile. -/
theorem recoverTile_eq (h : RealisesArcs R σ₀ i) (x : Cell) (hx : R.Material x) :
    R.recoverTile x = some (tiling (lapIter i σ₀) x) := by
  unfold StoredArcState.recoverTile
  by_cases h0 : HasArc R.arcs0 x
  · simp only [h0, ↓reduceIte]
    rw [h.arcs0, tileFrom_arcsOf]
    rw [h.arcs0] at h0
    simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases hA : HasArc R.arcsAtt x
    · simp only [hA, ↓reduceIte]
      rw [h.arcsAtt, tileFrom_arcsOf]
      rw [h.arcsAtt] at hA
      simp only [hA, ↓reduceIte]
    · simp only [hA, ↓reduceIte]
      have ht := h.tile_next_of_not_gamma x h0
      by_cases h1 : HasArc R.arcs1 x
      · simp only [h1, ↓reduceIte]
        rw [h.arcs1, tileFrom_arcsOf]
        rw [h.arcs1] at h1
        simp only [h1, ↓reduceIte, ht]
      · simp only [h1, ↓reduceIte]
        have hF : HasArc R.arcsFos x := by
          rcases hx with hh | hh | hh | hh
          · exact absurd hh h0
          · exact absurd hh hA
          · exact absurd hh h1
          · exact hh
        simp only [hF, ↓reduceIte]
        rw [h.arcsFos, tileFrom_arcsOf]
        rw [h.arcsFos] at hF
        simp only [hF, ↓reduceIte, ht]

/-- **K1, the rotor.** On the material the recovered rotor is the T_i rotor. -/
theorem recoverRotor_eq (h : RealisesArcs R σ₀ i) (x : Cell) (hx : R.Material x) :
    R.recoverRotor x = some (rotorOf (lapIter i σ₀ x)) := by
  unfold StoredArcState.recoverRotor
  rw [h.recoverTile_eq x hx]
  show some (rotorOfTile (oddColour x) (tiling (lapIter i σ₀) x)) = _
  rw [rotorOfTile_tiling]

/-- The T_{i+1} rotor on the material, through F0. -/
theorem recoverRotor1_eq (h : RealisesArcs R σ₀ i) (x : Cell) (hx : R.Material x) :
    R.recoverRotor1 x = some (rotorOf (lapIter (i + 1) σ₀ x)) := by
  unfold StoredArcState.recoverRotor1
  rw [h.recoverRotor_eq x hx]
  show some (if R.F0 x then Tile.switchRotor (rotorOf (lapIter i σ₀ x)) else rotorOf (lapIter i σ₀ x)) = _
  rw [h.F0, lapIter_succ', rotorOf_lapSymbols]

/-- The T_{i+2} rotor on the material, through F0 and F1. -/
theorem recoverRotor2_eq (h : RealisesArcs R σ₀ i) (x : Cell) (hx : R.Material x) :
    R.recoverRotor2 x = some (rotorOf (lapIter (i + 2) σ₀ x)) := by
  unfold StoredArcState.recoverRotor2
  rw [h.recoverRotor1_eq x hx]
  show some (if R.F1 x then Tile.switchRotor (rotorOf (lapIter (i + 1) σ₀ x))
    else rotorOf (lapIter (i + 1) σ₀ x)) = _
  have e2 : lapIter (i + 2) σ₀ = lapSymbols (lapIter (i + 1) σ₀) := lapIter_succ' (i + 1) σ₀
  rw [h.F1, e2, rotorOf_lapSymbols]

/-- The three recovered rotor fields agree with the ACTUAL return states of a block-aligned start. -/
theorem recoverRotor_actual (h : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (x : Cell)
    (hx : R.Material x) :
    R.recoverRotor x = some (rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols x)) ∧
    R.recoverRotor1 x = some (rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols x)) ∧
    R.recoverRotor2 x = some (rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) := by
  rw [W_returnTime_symbols σ₀ hb i, W_returnTime_symbols σ₀ hb (i + 1), W_returnTime_symbols σ₀ hb (i + 2)]
  exact ⟨h.recoverRotor_eq x hx, h.recoverRotor1_eq x hx, h.recoverRotor2_eq x hx⟩

/-! ### Overlaps between the stored collections -/

/-- A cell on Γ_i and on a lap-i companion (a site): both collections answer the T_i tile. -/
theorem arcs0_att_overlap (h : RealisesArcs R σ₀ i) (x : Cell) (h0 : HasArc R.arcs0 x)
    (hA : HasArc R.arcsAtt x) : tileFrom R.arcs0 x = tileFrom R.arcsAtt x := by
  rw [h.arcs0, h.arcsAtt, tileFrom_arcsOf, tileFrom_arcsOf]
  rw [h.arcs0] at h0
  rw [h.arcsAtt] at hA
  simp only [h0, hA, ↓reduceIte]

/-- A cell on Γ_{i+1} and on a lap-(i+1) fossil: both collections answer the T_{i+1} tile. -/
theorem arcs1_fos_overlap (h : RealisesArcs R σ₀ i) (x : Cell) (h1 : HasArc R.arcs1 x)
    (hF : HasArc R.arcsFos x) : tileFrom R.arcs1 x = tileFrom R.arcsFos x := by
  rw [h.arcs1, h.arcsFos, tileFrom_arcsOf, tileFrom_arcsOf]
  rw [h.arcs1] at h1
  rw [h.arcsFos] at hF
  simp only [h1, hF, ↓reduceIte]

/-- **The next-time candidate, reconciled through F0.** On a cell carrying a Γ_{i+1} arc the next-tiling
collection answers the current tile switched exactly when the cell is in F0 — on a cell of Γ_i (where the
candidates of the two times can differ) this is the explicit accounting for F0; off Γ_i the cell is not in
F0 ⊆ cells(Γ_i) and the answer is the current tile (`next_candidate_off_gamma`). -/
theorem next_candidate_reconciled (h : RealisesArcs R σ₀ i) (x : Cell) (h1 : HasArc R.arcs1 x) :
    tileFrom R.arcs1 x =
      some (if R.F0 x then (tiling (lapIter i σ₀) x).switch else tiling (lapIter i σ₀) x) := by
  rw [h.arcs1, tileFrom_arcsOf]
  rw [h.arcs1] at h1
  simp only [h1, ↓reduceIte]
  rw [h.F0, lapIter_succ', tiling_lap]

/-- The same for a fossil arc. -/
theorem next_fossil_reconciled (h : RealisesArcs R σ₀ i) (x : Cell) (hF : HasArc R.arcsFos x) :
    tileFrom R.arcsFos x =
      some (if R.F0 x then (tiling (lapIter i σ₀) x).switch else tiling (lapIter i σ₀) x) := by
  rw [h.arcsFos, tileFrom_arcsOf]
  rw [h.arcsFos] at hF
  simp only [hF, ↓reduceIte]
  rw [h.F0, lapIter_succ', tiling_lap]

/-- Off Γ_i the next-time collections answer the current tile itself. -/
theorem next_candidate_off_gamma (h : RealisesArcs R σ₀ i) (x : Cell) (h0 : ¬ HasArc R.arcs0 x)
    (h1 : HasArc R.arcs1 x) : tileFrom R.arcs1 x = some (tiling (lapIter i σ₀) x) := by
  rw [h.arcs1, tileFrom_arcsOf]
  rw [h.arcs1] at h1
  simp only [h1, ↓reduceIte]
  rw [h.tile_next_of_not_gamma x h0]

end RealisesArcs

/-- **Extensionality.** Two actual block-aligned returns realising the same refined record have equal
recovered rotors on the material at the three stages. -/
theorem rotor_ext (σ₀ σ₀' : SymbolField) (i i' : Nat) (R : StoredArcState) (h : RealisesArcs R σ₀ i)
    (h' : RealisesArcs R σ₀' i') (x : Cell) (hx : R.Material x) :
    rotorOf (lapIter i σ₀ x) = rotorOf (lapIter i' σ₀' x) ∧
    rotorOf (lapIter (i + 1) σ₀ x) = rotorOf (lapIter (i' + 1) σ₀' x) ∧
    rotorOf (lapIter (i + 2) σ₀ x) = rotorOf (lapIter (i' + 2) σ₀' x) :=
  ⟨Option.some.inj ((h.recoverRotor_eq x hx).symm.trans (h'.recoverRotor_eq x hx)),
   Option.some.inj ((h.recoverRotor1_eq x hx).symm.trans (h'.recoverRotor1_eq x hx)),
   Option.some.inj ((h.recoverRotor2_eq x hx).symm.trans (h'.recoverRotor2_eq x hx))⟩

/-! ## The refined record of an actual return -/

/-- The refined record of the return T_i: the registered arcs of the actual stage tilings along the stored
curves, the stage counts and exchange sets, the visited set and the symbol parity restricted to their
domains. -/
noncomputable def observeArcs (σ₀ : SymbolField) (i : Nat) : StoredArcState where
  arcs0 := arcsOf (tiling (lapIter i σ₀)) (OnGamma (lapIter i σ₀))
  c0 := visitCount (lapIter i σ₀)
  F0 := Exchanged (lapIter i σ₀)
  arcsAtt := arcsOf (tiling (lapIter i σ₀)) (OnCompanion (lapIter i σ₀))
  arcs1 := arcsOf (tiling (lapIter (i + 1) σ₀)) (OnGamma (lapIter (i + 1) σ₀))
  c1 := visitCount (lapIter (i + 1) σ₀)
  F1 := Exchanged (lapIter (i + 1) σ₀)
  arcsFos := arcsOf (tiling (lapIter (i + 1) σ₀)) (OnCompanion (lapIter (i + 1) σ₀))
  N := fun x => visitedIter i σ₀ emptyVisited x.val
  π := fun x => parity (lapIter i σ₀ x.val)

theorem observeArcs_realises (σ₀ : SymbolField) (i : Nat) : RealisesArcs (observeArcs σ₀ i) σ₀ i where
  arcs0 := rfl
  arcsAtt := rfl
  arcs1 := rfl
  arcsFos := rfl
  c0 := rfl
  F0 := rfl
  c1 := rfl
  F1 := rfl
  N := fun _ _ => rfl
  π := fun _ _ => rfl

/-- The erasure of the actual return's refined record realises the observable record. -/
theorem observeArcs_erase_realises (σ₀ : SymbolField) (i : Nat) :
    Realises (observeArcs σ₀ i).erase σ₀ i :=
  (observeArcs_realises σ₀ i).erase_realises

/-- The refined record of an actual return of a block-aligned start: its arc collections are the registered
arcs of the ACTUAL return tilings along the actual curves (T_i for arcs0, arcsAtt; T_{i+1} for arcs1,
arcsFos), its counts and exchange sets those of the actual symbols, N the actual visited set, π the actual
symbol parity. -/
theorem observeArcs_actual (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) :
    (observeArcs σ₀ i).arcs0 =
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols)
        (OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols) ∧
    (observeArcs σ₀ i).arcsAtt =
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols)
        (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols) ∧
    (observeArcs σ₀ i).arcs1 =
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols)
        (OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols) ∧
    (observeArcs σ₀ i).arcsFos =
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols)
        (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols) ∧
    (observeArcs σ₀ i).c0 = visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols ∧
    (observeArcs σ₀ i).F0 = Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols ∧
    (observeArcs σ₀ i).c1 = visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols ∧
    (observeArcs σ₀ i).F1 = Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols ∧
    (∀ (x : Cell) (hx : (observeArcs σ₀ i).erase.NDom x),
      (observeArcs σ₀ i).N ⟨x, hx⟩ = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x) ∧
    (∀ (x : Cell) (hx : (observeArcs σ₀ i).erase.PiDom x),
      (observeArcs σ₀ i).π ⟨x, hx⟩ =
        parity ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols x)) := by
  rw [W_returnTime_symbols σ₀ hb i, W_returnTime_symbols σ₀ hb (i + 1), W_returnTime_visited σ₀ hb i]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end TurmiteLean.Parity
