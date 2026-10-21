import TurmiteLean.Parity.Itinerary

/-!
# Reflection conventions and frozen-tiling equivariance

THEOREM.md Step 9's reflection ς : (x₁, x₂) ↦ (x₁, −1 − x₂) on cells is `reflectCell`; it fixes the line
x₂ = −½ pointwise (in the lattice's doubled midpoint coordinates: (u, v) ↦ (u, −2 − v), fixing v = −1,
`midpoint_reflect`), interchanges the two checkerboard colours (`oddColour_reflect`) and fixes no cell.
On sides north and south interchange, east and west are fixed (`reflectSide`); on half-edges
`reflectHalfEdge ⟨c, s⟩ = ⟨ς c, ς s⟩`. Proved from the definitions: involutivity, neighbour and cross
compatibility (`neighbour_reflect`, `cross_reflect`), the colour change.

**Three representatives are kept apart.** The RAW reflection of a half-edge, `reflectHalfEdge`, reverses
entry status (`isEntry_reflect`: an entry side of a cell becomes an exit side of the image cell, the
colours having changed) and sends the axis edge to the OTHER representative of the same physical edge,
`cross axisEdge` (`reflectHalfEdge_axis`); it does not fix that half-edge. The reflected PHYSICAL edge is the
cross-pair {ς p, cross (ς p)} (`cross_reflect`), with the same midpoint image for both members
(`midpoint_reflectEntry`). The ENTRY-PRESERVING representative `reflectEntry p = cross (reflectHalfEdge p)`
keeps entry status (`isEntry_reflectEntry`) and fixes the axis edge (`reflectEntry_axis`). The entry
representative of the reflected LOCAL ARC of an entry half-edge is the tile mate of the raw image
(`arcEntry_reflect`), which is the raw image of the arc's exit side.

**Frozen-tiling equivariance** for a reflection-invariant symbol field (`ReflInvariant σ`): the tile at the
image cell is the switched tile (`tiling_reflect` — the manuscript's "same rotor, other colour"), the tile
pairing commutes with the raw reflection (`internal_reflect`, via `switch_mate_reflect`), and so does the
frozen step `Q = cross ∘ internal` on RAW half-edges (`Q_reflect`, `power_reflect`); curve connectivity is
preserved (`connected_reflect`, `connected_reflect_iff`) and the distinguished origin component is
invariant, the axis edge's two representatives accounted for (`onGamma_reflect`). On the entry-preserving
representation the frozen step is REVERSED: `reflectEntry (Q p) = Qinv (reflectEntry p)` (`reflectEntry_Q`,
`power_reflectEntry`), and the directed itinerary of the origin curve satisfies the manuscript's
ς(m_j) = m_{−j}: `reflectEntry (itinerary σ n) = itinerary σ (L − n)` (`reflectEntry_itinerary`). Spatial
reflection is thus NOT identified with reversal of every directed representation: raw half-edges are
carried forward, entry representatives backward.

Everything is stated in the existing tiling and connectivity model; no geometric reflection theorem is
assumed.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The reflection on cells, sides and half-edges -/

/-- ς(x₁, x₂) = (x₁, −1 − x₂). -/
def reflectCell (c : Cell) : Cell := (c.1, -1 - c.2)

/-- North and south interchange; east and west are fixed. -/
def reflectSide : Side → Side
  | .north => .south
  | .south => .north
  | .east => .east
  | .west => .west

/-- The raw reflection of a half-edge. -/
def reflectHalfEdge (p : LatticeHalfEdge) : LatticeHalfEdge := ⟨reflectCell p.cell, reflectSide p.side⟩

/-- The entry-preserving reflected representative: the other representative of the reflected physical edge. -/
def reflectEntry (p : LatticeHalfEdge) : LatticeHalfEdge := cross (reflectHalfEdge p)

theorem reflectCell_involutive (c : Cell) : reflectCell (reflectCell c) = c := by
  obtain ⟨x, y⟩ := c
  apply Prod.ext
  · rfl
  · show -1 - (-1 - y) = y
    omega

theorem reflectCell_ne (c : Cell) : reflectCell c ≠ c := by
  obtain ⟨x, y⟩ := c
  intro h
  have := congrArg Prod.snd h
  simp only [reflectCell] at this
  omega

theorem reflectSide_involutive (s : Side) : reflectSide (reflectSide s) = s := by cases s <;> rfl

theorem reflectHalfEdge_involutive (p : LatticeHalfEdge) : reflectHalfEdge (reflectHalfEdge p) = p := by
  obtain ⟨c, s⟩ := p
  show (⟨reflectCell (reflectCell c), reflectSide (reflectSide s)⟩ : LatticeHalfEdge) = ⟨c, s⟩
  rw [reflectCell_involutive, reflectSide_involutive]

theorem reflectHalfEdge_cell (p : LatticeHalfEdge) : (reflectHalfEdge p).cell = reflectCell p.cell := rfl
theorem reflectHalfEdge_side (p : LatticeHalfEdge) : (reflectHalfEdge p).side = reflectSide p.side := rfl

theorem reflectSide_opposite (s : Side) : (reflectSide s).opposite = reflectSide s.opposite := by
  cases s <;> rfl

/-- Neighbour compatibility. -/
theorem neighbour_reflect (c : Cell) (s : Side) :
    neighbour (reflectCell c) (reflectSide s) = reflectCell (neighbour c s) := by
  obtain ⟨x, y⟩ := c
  cases s <;> apply Prod.ext <;> simp [neighbour, reflectCell, reflectSide] <;> omega

/-- Cross compatibility: the raw reflection commutes with the external matching. -/
theorem cross_reflect (p : LatticeHalfEdge) : cross (reflectHalfEdge p) = reflectHalfEdge (cross p) := by
  obtain ⟨c, s⟩ := p
  show (⟨neighbour (reflectCell c) (reflectSide s), (reflectSide s).opposite⟩ : LatticeHalfEdge) =
    ⟨reflectCell (neighbour c s), reflectSide s.opposite⟩
  rw [neighbour_reflect, reflectSide_opposite]

theorem reflectEntry_involutive (p : LatticeHalfEdge) : reflectEntry (reflectEntry p) = p := by
  unfold reflectEntry
  rw [cross_reflect, cross_involutive, reflectHalfEdge_involutive]

/-- The induced checkerboard-colour change. -/
theorem oddColour_reflect (c : Cell) : oddColour (reflectCell c) = !oddColour c := by
  obtain ⟨x, y⟩ := c
  show decide ((x + (-1 - y)) % 2 = 1) = !decide ((x + y) % 2 = 1)
  by_cases h : (x + y) % 2 = 1
  · have h' : ¬ ((x + (-1 - y)) % 2 = 1) := by omega
    simp [h, h']
  · have h' : (x + (-1 - y)) % 2 = 1 := by omega
    simp [h, h']

/-- In the doubled midpoint coordinates the reflection is (u, v) ↦ (u, −2 − v), fixing v = −1. -/
theorem midpoint_reflect (p : LatticeHalfEdge) :
    midpoint (reflectHalfEdge p) = ((midpoint p).1, -2 - (midpoint p).2) := by
  obtain ⟨⟨x, y⟩, s⟩ := p
  cases s <;> apply Prod.ext <;> simp [midpoint, reflectHalfEdge, reflectCell, reflectSide] <;> omega

/-- Both representatives of the reflected physical edge have the reflected midpoint. -/
theorem midpoint_reflectEntry (p : LatticeHalfEdge) : midpoint (reflectEntry p) = midpoint (reflectHalfEdge p) :=
  cross_midpoint _

theorem midpoint_fixed_iff (p : LatticeHalfEdge) :
    midpoint (reflectHalfEdge p) = midpoint p ↔ (midpoint p).2 = -1 := by
  rw [midpoint_reflect]
  constructor
  · intro h
    have := congrArg Prod.snd h
    simp only at this
    omega
  · intro h
    apply Prod.ext
    · rfl
    · show -2 - (midpoint p).2 = (midpoint p).2
      omega

/-! ## Entry status and the axis edge -/

theorem entryB_reflect (odd : Bool) (s : Side) : entryB (!odd) (reflectSide s) = !entryB odd s := by
  cases odd <;> cases s <;> rfl

/-- The raw reflection reverses entry status. -/
theorem isEntry_reflect (p : LatticeHalfEdge) :
    TruchetOrientation.isEntry (reflectHalfEdge p) = !TruchetOrientation.isEntry p := by
  obtain ⟨c, s⟩ := p
  rw [isEntry_eq', isEntry_eq']
  show entryB (oddColour (reflectCell c)) (reflectSide s) = !entryB (oddColour c) s
  rw [oddColour_reflect, entryB_reflect]

/-- The entry-preserving representative keeps entry status. -/
theorem isEntry_reflectEntry (p : LatticeHalfEdge) :
    TruchetOrientation.isEntry (reflectEntry p) = TruchetOrientation.isEntry p := by
  unfold reflectEntry
  rw [TruchetOrientation.cross_entry, isEntry_reflect, Bool.not_not]

/-- The raw reflection sends the axis edge to the other representative of the same physical edge. -/
theorem reflectHalfEdge_axis : reflectHalfEdge axisEdge = cross axisEdge := by decide

theorem reflectHalfEdge_axis_ne : reflectHalfEdge axisEdge ≠ axisEdge := by
  rw [reflectHalfEdge_axis]
  exact cross_ne _

/-- The entry-preserving representative fixes the axis edge. -/
theorem reflectEntry_axis : reflectEntry axisEdge = axisEdge := by
  unfold reflectEntry
  rw [reflectHalfEdge_axis, cross_involutive]

/-! ## Reflection-invariant symbol fields and tile equivariance -/

/-- A reflection-invariant symbol field. -/
def ReflInvariant (σ : SymbolField) : Prop := ∀ c, σ (reflectCell c) = σ c

/-- Changing the colour switches the tile of a rotor. -/
theorem ofRotor_not (b : Bool) (r : Rotor) : Tile.ofRotor (!b) r = (Tile.ofRotor b r).switch := by
  cases b <;> cases r <;> rfl

/-- The switched tile's pairing is the reflected pairing. -/
theorem switch_mate_reflect (t : Tile) (s : Side) : t.switch.mate (reflectSide s) = reflectSide (t.mate s) := by
  cases t <;> cases s <;> rfl

section Invariant
variable {σ : SymbolField}

/-- The tile at the image cell is the switched tile (same rotor, other colour). -/
theorem tiling_reflect (hρ : ReflInvariant σ) (c : Cell) : tiling σ (reflectCell c) = (tiling σ c).switch := by
  rw [tiling_apply, tiling_apply, hρ c, oddColour_reflect, ofRotor_not]

/-- The tile pairing commutes with the raw reflection. -/
theorem internal_reflect (hρ : ReflInvariant σ) (p : LatticeHalfEdge) :
    (tiling σ).internal (reflectHalfEdge p) = reflectHalfEdge ((tiling σ).internal p) := by
  obtain ⟨c, s⟩ := p
  show (⟨reflectCell c, (tiling σ (reflectCell c)).mate (reflectSide s)⟩ : LatticeHalfEdge) =
    ⟨reflectCell c, reflectSide ((tiling σ c).mate s)⟩
  rw [tiling_reflect hρ, switch_mate_reflect]

/-- The entry representative of the reflected local arc of an entry side is the reflected exit side. -/
theorem arcEntry_reflect (hρ : ReflInvariant σ) (x : Cell) (s : Side) (hs : entryB (oddColour x) s = true) :
    arcEntry (oddColour (reflectCell x)) (tiling σ (reflectCell x)) (reflectSide s) =
      reflectSide ((tiling σ x).mate s) := by
  unfold arcEntry
  rw [oddColour_reflect, entryB_reflect, hs, tiling_reflect hρ, switch_mate_reflect]
  rfl

/-- The frozen step on raw half-edges commutes with the raw reflection. -/
theorem Q_reflect (hρ : ReflInvariant σ) (p : LatticeHalfEdge) :
    (tiling σ).curveGraph.Q (reflectHalfEdge p) = reflectHalfEdge ((tiling σ).curveGraph.Q p) := by
  show cross ((tiling σ).internal (reflectHalfEdge p)) = reflectHalfEdge (cross ((tiling σ).internal p))
  rw [internal_reflect hρ, cross_reflect]

theorem power_reflect (hρ : ReflInvariant σ) (n : Nat) (p : LatticeHalfEdge) :
    (tiling σ).curveGraph.power n (reflectHalfEdge p) = reflectHalfEdge ((tiling σ).curveGraph.power n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [AlternatingGraph.power_succ, AlternatingGraph.power_succ, ih, Q_reflect hρ]

/-- Curve connectivity is preserved by the raw reflection. -/
theorem connected_reflect (hρ : ReflInvariant σ) {p q : LatticeHalfEdge} (h : (tiling σ).CurveConnected p q) :
    (tiling σ).CurveConnected (reflectHalfEdge p) (reflectHalfEdge q) := by
  induction h with
  | refl => exact .refl _
  | @segment q _ ih =>
    show (tiling σ).CurveConnected (reflectHalfEdge p) (reflectHalfEdge (cross q))
    rw [← cross_reflect]
    exact ih.segment
  | @repairing q _ ih =>
    show (tiling σ).CurveConnected (reflectHalfEdge p) (reflectHalfEdge ((tiling σ).internal q))
    rw [← internal_reflect hρ]
    exact ih.repairing

theorem connected_reflect_iff (hρ : ReflInvariant σ) (p q : LatticeHalfEdge) :
    (tiling σ).CurveConnected (reflectHalfEdge p) (reflectHalfEdge q) ↔ (tiling σ).CurveConnected p q := by
  constructor
  · intro h
    have h' := connected_reflect hρ h
    rw [reflectHalfEdge_involutive, reflectHalfEdge_involutive] at h'
    exact h'
  · exact connected_reflect hρ

/-- The raw image and the entry-preserving image lie on the same curve. -/
theorem connected_reflectEntry (hρ : ReflInvariant σ) {p q : LatticeHalfEdge} (h : (tiling σ).CurveConnected p q) :
    (tiling σ).CurveConnected (reflectEntry p) (reflectEntry q) := by
  have h1 := connected_reflect hρ h
  have h2 : (tiling σ).CurveConnected (reflectHalfEdge p) (reflectEntry p) :=
    (AlternatingGraph.Connected.refl (G := (tiling σ).curveGraph) _).segment
  exact (tiling σ).curveGraph.connected_trans ((tiling σ).curveGraph.connected_symm h2) h1.segment

theorem connected_reflectEntry_iff (hρ : ReflInvariant σ) (p q : LatticeHalfEdge) :
    (tiling σ).CurveConnected (reflectEntry p) (reflectEntry q) ↔ (tiling σ).CurveConnected p q := by
  constructor
  · intro h
    have h' := connected_reflectEntry hρ h
    rw [reflectEntry_involutive, reflectEntry_involutive] at h'
    exact h'
  · exact connected_reflectEntry hρ

/-- **The origin component is invariant**, both representatives of the axis edge accounted for: the raw
image of the axis edge is `cross axisEdge`, which is connected to the axis edge by the external matching. -/
theorem onGamma_reflect (hρ : ReflInvariant σ) (p : LatticeHalfEdge) :
    OnGamma σ (reflectHalfEdge p) ↔ OnGamma σ p := by
  have hax : (tiling σ).CurveConnected axisEdge (cross axisEdge) :=
    (AlternatingGraph.Connected.refl (G := (tiling σ).curveGraph) _).segment
  constructor
  · intro h
    have h' := connected_reflect hρ h
    rw [reflectHalfEdge_involutive, reflectHalfEdge_axis] at h'
    exact (tiling σ).curveGraph.connected_trans hax h'
  · intro h
    have h' := connected_reflect hρ h
    rw [reflectHalfEdge_axis] at h'
    exact (tiling σ).curveGraph.connected_trans hax h'

theorem onGamma_reflectEntry (hρ : ReflInvariant σ) (p : LatticeHalfEdge) :
    OnGamma σ (reflectEntry p) ↔ OnGamma σ p := by
  unfold reflectEntry
  rw [onGamma_cross, onGamma_reflect hρ]

/-- Membership of the origin curve at the image cell, side by side. -/
theorem onGamma_reflect_side (hρ : ReflInvariant σ) (x : Cell) (s : Side) :
    OnGamma σ ⟨reflectCell x, s⟩ ↔ OnGamma σ ⟨x, reflectSide s⟩ := by
  have h : (⟨reflectCell x, s⟩ : LatticeHalfEdge) = reflectHalfEdge ⟨x, reflectSide s⟩ := by
    show _ = (⟨reflectCell x, reflectSide (reflectSide s)⟩ : LatticeHalfEdge)
    rw [reflectSide_involutive]
  rw [h, onGamma_reflect hρ]

/-! ## The entry-preserving representation reverses the traversal -/

/-- On entry representatives the frozen step is reversed: ς(Q p) = Q⁻¹(ς p). -/
theorem reflectEntry_Q (hρ : ReflInvariant σ) (p : LatticeHalfEdge) :
    reflectEntry ((tiling σ).curveGraph.Q p) = (tiling σ).curveGraph.Qinv (reflectEntry p) := by
  show cross (reflectHalfEdge (cross ((tiling σ).internal p))) =
    (tiling σ).internal (cross (cross (reflectHalfEdge p)))
  rw [cross_reflect, cross_involutive, cross_involutive, internal_reflect hρ]

theorem Q_reflectEntry_Q (hρ : ReflInvariant σ) (p : LatticeHalfEdge) :
    (tiling σ).curveGraph.Q (reflectEntry ((tiling σ).curveGraph.Q p)) = reflectEntry p := by
  rw [reflectEntry_Q hρ, AlternatingGraph.q_qinv]

theorem power_reflectEntry (hρ : ReflInvariant σ) (n : Nat) : ∀ p : LatticeHalfEdge,
    (tiling σ).curveGraph.power n (reflectEntry ((tiling σ).curveGraph.power n p)) = reflectEntry p := by
  induction n with
  | zero => intro p; rfl
  | succ n ih =>
    intro p
    rw [AlternatingGraph.power_succ_right, AlternatingGraph.power_succ, reflectEntry_Q hρ,
      AlternatingGraph.q_qinv, ih]

/-- ς(m_j) = m_{L−j}: the entry-preserving reflection reverses the directed itinerary of the origin curve
within one period. -/
theorem reflectEntry_itinerary (hρ : ReflInvariant σ) (lap : Lap σ) (n : Nat) (hn : n ≤ lap.length) :
    reflectEntry (itinerary σ n) = itinerary σ (lap.length - n) := by
  apply (tiling σ).curveGraph.power_injective n
  have h1 : (tiling σ).curveGraph.power n (reflectEntry (itinerary σ n)) = axisEdge := by
    unfold itinerary
    rw [power_reflectEntry hρ n axisEdge, reflectEntry_axis]
  have h2 : (tiling σ).curveGraph.power n (itinerary σ (lap.length - n)) = axisEdge := by
    unfold itinerary
    rw [← AlternatingGraph.power_add, Nat.add_sub_cancel' hn]
    exact lap.period
  rw [h1, h2]

end Invariant

end TurmiteLean.Parity
