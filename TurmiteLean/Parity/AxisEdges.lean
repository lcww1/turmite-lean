import TurmiteLean.Parity.Reflection

/-!
# Axis-edge conventions and the side of the mirror line

The axis edges e_k of THEOREM-ADDENDUM-3-DRAFT.md §3.1 — the horizontal edges between the rows x₂ = −1 and
x₂ = 0 — are represented by `axisHalfEdge k = ⟨(k, 0), south⟩`, the south half-edge of the cell (k, 0); its
cross-partner `⟨(k, −1), north⟩` represents the same physical edge (`cross_axisHalfEdge`), and
`axisHalfEdge_zero : axisHalfEdge 0 = axisEdge`. In the lattice's doubled midpoint coordinates the mirror
line is the second coordinate −1 (`OnMirrorLine`); the half-edges on it are exactly the axis half-edges and
their partners (`onMirrorLine_iff`), both with midpoint (2k, −1) (`midpoint_axisHalfEdge`,
`midpoint_cross_axisHalfEdge`), and they are exactly the fixed points of the entry-preserving reflection
(`reflectEntry_fixed_iff`) — the correspondence between an axis midpoint, its two representatives and the
fixed points.

**The one-way direction rule** from checkerboard entry status: `axisHalfEdge k` is an entry half-edge iff k
is even (`isEntry_axisHalfEdge_iff`) — entering the cell (k, 0) through its south side, i.e. crossing e_k
NORTHWARD into row 0 — and its partner is an entry half-edge iff k is odd (`isEntry_cross_axisHalfEdge_iff`)
— entering (k, −1) through its north side, i.e. crossing SOUTHWARD into row −1. `axisEntry k` is the
appropriate entry representative (`axisEntry_even`, `axisEntry_odd`, `isEntry_axisEntry`). Since the
frozen itinerary consists of entry half-edges, the exit representative is never an itinerary element
(`itinerary_ne_exit`): the absence of an impossible traversal direction, which is distinct from the absence
of the physical edge from the origin curve (`onGamma_axisHalfEdge_cross_iff`: membership is a property of
the physical edge).

**The side of the line.** `AboveLine p` says the cell of p has row ≥ 0. One frozen step changes the side
exactly when it lands on the mirror line (`aboveLine_step`): a step from row 0 southward lands on the
partner of an axis edge, a step from row −1 northward lands on an axis edge, and every other step keeps the
side — proved from the neighbour steps alone, for any configuration. `step_southward` / `step_northward`
identify the landing half-edge in those two cases. These are the ingredients of the discrete cut argument
of the next module; nothing here assumes reflection invariance, a lap, or any planar or Jordan-curve fact.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The axis edges and their representatives -/

/-- e_k: the south half-edge of the cell (k, 0). -/
def axisHalfEdge (k : Int) : LatticeHalfEdge := ⟨(k, 0), .south⟩

theorem axisHalfEdge_zero : axisHalfEdge 0 = axisEdge := rfl

/-- The cross-partner of e_k: the north half-edge of the cell (k, −1), the same physical edge. -/
theorem cross_axisHalfEdge (k : Int) : cross (axisHalfEdge k) = ⟨(k, -1), .north⟩ := by
  show (⟨(k, 0 - 1), Side.north⟩ : LatticeHalfEdge) = ⟨(k, -1), .north⟩
  rfl

theorem axisHalfEdge_cell (k : Int) : (axisHalfEdge k).cell = (k, 0) := rfl
theorem axisHalfEdge_side (k : Int) : (axisHalfEdge k).side = .south := rfl

theorem axisHalfEdge_injective {k k' : Int} (h : axisHalfEdge k = axisHalfEdge k') : k = k' :=
  congrArg (fun p : LatticeHalfEdge => p.cell.1) h

/-- The mirror line in doubled midpoint coordinates: second coordinate −1. -/
def OnMirrorLine (p : LatticeHalfEdge) : Prop := (midpoint p).2 = -1

theorem midpoint_axisHalfEdge (k : Int) : midpoint (axisHalfEdge k) = (2 * k, -1) := by
  show ((2 * k, 2 * (0 : Int) - 1) : Cell) = (2 * k, -1)
  rfl

theorem midpoint_cross_axisHalfEdge (k : Int) : midpoint (cross (axisHalfEdge k)) = (2 * k, -1) := by
  rw [cross_midpoint, midpoint_axisHalfEdge]

theorem onMirrorLine_axisHalfEdge (k : Int) : OnMirrorLine (axisHalfEdge k) := by
  show (midpoint (axisHalfEdge k)).2 = -1
  rw [midpoint_axisHalfEdge]

theorem onMirrorLine_cross_axisHalfEdge (k : Int) : OnMirrorLine (cross (axisHalfEdge k)) := by
  show (midpoint (cross (axisHalfEdge k))).2 = -1
  rw [midpoint_cross_axisHalfEdge]

/-- The half-edges on the mirror line are exactly the axis half-edges and their partners. -/
theorem onMirrorLine_iff (p : LatticeHalfEdge) :
    OnMirrorLine p ↔ ∃ k, p = axisHalfEdge k ∨ p = cross (axisHalfEdge k) := by
  obtain ⟨⟨x, y⟩, s⟩ := p
  constructor
  · intro h
    cases s
    · -- north: y = −1, the partner of e_x
      have hy : y = -1 := by
        have h' : 2 * y + 1 = -1 := h
        omega
      refine ⟨x, Or.inr ?_⟩
      rw [cross_axisHalfEdge, hy]
    · exfalso
      have h' : 2 * y = -1 := h
      omega
    · have hy : y = 0 := by
        have h' : 2 * y - 1 = -1 := h
        omega
      refine ⟨x, Or.inl ?_⟩
      rw [hy]
      rfl
    · exfalso
      have h' : 2 * y = -1 := h
      omega
  · rintro ⟨k, h | h⟩
    · rw [h]; exact onMirrorLine_axisHalfEdge k
    · rw [h]; exact onMirrorLine_cross_axisHalfEdge k

/-- The fixed points of the entry-preserving reflection are exactly the half-edges on the mirror line. -/
theorem reflectEntry_fixed_iff (p : LatticeHalfEdge) : reflectEntry p = p ↔ OnMirrorLine p := by
  obtain ⟨⟨x, y⟩, s⟩ := p
  unfold OnMirrorLine
  cases s
  · show (⟨(x, -1 - y - 1), Side.north⟩ : LatticeHalfEdge) = ⟨(x, y), .north⟩ ↔ 2 * y + 1 = -1
    constructor
    · intro h
      have := congrArg (fun q : LatticeHalfEdge => q.cell.2) h
      simp only at this
      omega
    · intro h
      have hy : y = -1 := by omega
      subst hy
      rfl
  · show (⟨(x + 1, -1 - y), Side.west⟩ : LatticeHalfEdge) = ⟨(x, y), .east⟩ ↔ 2 * y = -1
    constructor
    · intro h
      have := congrArg HalfEdge.side h
      cases this
    · intro h
      exfalso
      omega
  · show (⟨(x, -1 - y + 1), Side.south⟩ : LatticeHalfEdge) = ⟨(x, y), .south⟩ ↔ 2 * y - 1 = -1
    constructor
    · intro h
      have := congrArg (fun q : LatticeHalfEdge => q.cell.2) h
      simp only at this
      omega
    · intro h
      have hy : y = 0 := by omega
      subst hy
      rfl
  · show (⟨(x - 1, -1 - y), Side.east⟩ : LatticeHalfEdge) = ⟨(x, y), .west⟩ ↔ 2 * y = -1
    constructor
    · intro h
      have := congrArg HalfEdge.side h
      cases this
    · intro h
      exfalso
      omega

/-! ## The one-way direction rule -/

/-- e_k is an entry half-edge iff k is even: the walker enters (k, 0) from below — a northward crossing. -/
theorem isEntry_axisHalfEdge_iff (k : Int) : TruchetOrientation.isEntry (axisHalfEdge k) = true ↔ k % 2 = 0 := by
  rw [isEntry_eq']
  show (!decide ((k + 0) % 2 = 1)) = true ↔ k % 2 = 0
  by_cases h : (k + 0) % 2 = 1
  · simp only [h, decide_true, Bool.not_true]
    constructor
    · intro h'; cases h'
    · intro h'; omega
  · simp only [h, decide_false, Bool.not_false]
    constructor
    · intro _; omega
    · intro _; trivial

/-- The partner of e_k is an entry half-edge iff k is odd: the walker enters (k, −1) from above — a southward
crossing. -/
theorem isEntry_cross_axisHalfEdge_iff (k : Int) :
    TruchetOrientation.isEntry (cross (axisHalfEdge k)) = true ↔ k % 2 = 1 := by
  rw [TruchetOrientation.cross_entry]
  by_cases h : k % 2 = 0
  · rw [(isEntry_axisHalfEdge_iff k).mpr h]
    constructor
    · intro h'; cases h'
    · intro h'; omega
  · have h' : TruchetOrientation.isEntry (axisHalfEdge k) = false := by
      cases hh : TruchetOrientation.isEntry (axisHalfEdge k)
      · rfl
      · exact absurd ((isEntry_axisHalfEdge_iff k).mp hh) h
    rw [h']
    constructor
    · intro _; omega
    · intro _; rfl

/-- The entry representative of the physical edge e_k. -/
noncomputable def axisEntry (k : Int) : LatticeHalfEdge :=
  if k % 2 = 0 then axisHalfEdge k else cross (axisHalfEdge k)

theorem axisEntry_even (k : Int) (h : k % 2 = 0) : axisEntry k = axisHalfEdge k := by
  have hc : (k % 2 = 0) = True := eq_true h
  simp only [axisEntry, hc, ↓reduceIte]

theorem axisEntry_odd (k : Int) (h : k % 2 = 1) : axisEntry k = cross (axisHalfEdge k) := by
  have hc : (k % 2 = 0) = False := eq_false (by omega)
  simp only [axisEntry, hc, ↓reduceIte]

theorem isEntry_axisEntry (k : Int) : TruchetOrientation.isEntry (axisEntry k) = true := by
  by_cases h : k % 2 = 0
  · rw [axisEntry_even k h]
    exact (isEntry_axisHalfEdge_iff k).mpr h
  · rw [axisEntry_odd k (by omega)]
    exact (isEntry_cross_axisHalfEdge_iff k).mpr (by omega)

theorem midpoint_axisEntry (k : Int) : midpoint (axisEntry k) = (2 * k, -1) := by
  by_cases h : k % 2 = 0
  · rw [axisEntry_even k h, midpoint_axisHalfEdge]
  · rw [axisEntry_odd k (by omega), midpoint_cross_axisHalfEdge]

/-- The itinerary never contains an exit half-edge: the absence of an impossible traversal direction. -/
theorem itinerary_ne_exit (σ : SymbolField) (n : Nat) (p : LatticeHalfEdge)
    (hp : TruchetOrientation.isEntry p = false) : itinerary σ n ≠ p := by
  intro h
  have := itinerary_entry σ n
  rw [h, hp] at this
  cases this

/-- Membership of the origin curve is a property of the physical edge: both representatives or neither. -/
theorem onGamma_axisHalfEdge_cross_iff (σ : SymbolField) (k : Int) :
    OnGamma σ (cross (axisHalfEdge k)) ↔ OnGamma σ (axisHalfEdge k) :=
  onGamma_cross σ _

/-! ## The side of the mirror line and one frozen step -/

/-- The cell of p lies in a row ≥ 0 (above the mirror line). -/
def AboveLine (p : LatticeHalfEdge) : Prop := 0 ≤ p.cell.2

theorem aboveLine_axisEdge : AboveLine axisEdge := by
  show (0 : Int) ≤ 0
  exact Int.le_refl 0

theorem onMirrorLine_axisEdge : OnMirrorLine axisEdge := onMirrorLine_axisHalfEdge 0

/-- **One frozen step changes the side of the mirror line exactly when it lands on the line** — from the
neighbour steps, for any configuration. -/
theorem aboveLine_step (T : Configuration) (p : LatticeHalfEdge) :
    AboveLine (T.curveGraph.Q p) ↔ (AboveLine p ↔ ¬ OnMirrorLine (T.curveGraph.Q p)) := by
  obtain ⟨⟨x, y⟩, s⟩ := p
  show AboveLine (cross ⟨(x, y), (T (x, y)).mate s⟩) ↔
    (AboveLine ⟨(x, y), s⟩ ↔ ¬ OnMirrorLine (cross ⟨(x, y), (T (x, y)).mate s⟩))
  generalize (T (x, y)).mate s = t
  cases t <;> simp only [AboveLine, OnMirrorLine, cross, neighbour, Side.opposite, midpoint] <;> omega

/-- A step from above the line to below lands on the partner of an axis edge: the cell was in row 0, the exit
side south, the landing half-edge ⟨(column, −1), north⟩. -/
theorem step_southward (T : Configuration) (p : LatticeHalfEdge) (ha : AboveLine p)
    (hn : ¬ AboveLine (T.curveGraph.Q p)) :
    (T.curveGraph.Q p).cell.1 = p.cell.1 ∧ (T.curveGraph.Q p).cell.2 = -1 ∧
      (T.curveGraph.Q p).side = .north ∧ p.cell.2 = 0 := by
  obtain ⟨⟨x, y⟩, s⟩ := p
  show (cross ⟨(x, y), (T (x, y)).mate s⟩).cell.1 = x ∧ (cross ⟨(x, y), (T (x, y)).mate s⟩).cell.2 = -1 ∧
    (cross ⟨(x, y), (T (x, y)).mate s⟩).side = .north ∧ y = 0
  have ha' : 0 ≤ y := ha
  have hn' : ¬ AboveLine (cross ⟨(x, y), (T (x, y)).mate s⟩) := hn
  generalize (T (x, y)).mate s = t at hn'
  cases t <;> simp only [AboveLine, cross, neighbour, Side.opposite] at hn' ⊢
  · exfalso; omega
  · exfalso; omega
  · exact ⟨trivial, by omega, trivial, by omega⟩
  · exfalso; omega

/-- A step from below the line to above lands on an axis edge: the cell was in row −1, the exit side north,
the landing half-edge ⟨(column, 0), south⟩. -/
theorem step_northward (T : Configuration) (p : LatticeHalfEdge) (ha : ¬ AboveLine p)
    (hn : AboveLine (T.curveGraph.Q p)) :
    (T.curveGraph.Q p).cell.1 = p.cell.1 ∧ (T.curveGraph.Q p).cell.2 = 0 ∧
      (T.curveGraph.Q p).side = .south ∧ p.cell.2 = -1 := by
  obtain ⟨⟨x, y⟩, s⟩ := p
  show (cross ⟨(x, y), (T (x, y)).mate s⟩).cell.1 = x ∧ (cross ⟨(x, y), (T (x, y)).mate s⟩).cell.2 = 0 ∧
    (cross ⟨(x, y), (T (x, y)).mate s⟩).side = .south ∧ y = -1
  have ha' : ¬ (0 ≤ y) := ha
  have hn' : AboveLine (cross ⟨(x, y), (T (x, y)).mate s⟩) := hn
  generalize (T (x, y)).mate s = t at hn'
  cases t <;> simp only [AboveLine, cross, neighbour, Side.opposite] at hn' ⊢
  · exact ⟨trivial, by omega, trivial, by omega⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end TurmiteLean.Parity
