import TurmiteLean.Highways.PlateauFourArcReduction.CornerPotential

/-!
# The four-arc reduction: a curve whose remaining sides all lie on one other curve is the loop of four tile arcs about one grid corner (new module)

New in the M2 milestone of 2026-12-16 on the four-arc reduction at gap three. It formalises the tiling-level core of
Proposition A of the paper audit `docs/m2_all_odd_support_curve_four_arc_audit.md`: its paragraphs [2.8] to [2.14],
in the form of the Lean target written out in its paragraph [6.3]. Until this module these were paper reasoning and
not kernel-checked. It imports the sibling module `TurmiteLean.Highways.PlateauFourArcReduction.CornerPotential`
only and nothing of the return theory; it changes no existing module.

**Definitions (new, transparent).** `FourArcLoop c z`: z is one of the eight half-edges ⟨c, north⟩, ⟨c, east⟩,
⟨c + (1,0), north⟩, ⟨c + (1,0), west⟩, ⟨c + (0,1), south⟩, ⟨c + (0,1), east⟩, ⟨c + (1,1), south⟩ and
⟨c + (1,1), west⟩: the four tile arcs that turn about the north-east corner of the cell c (the corner with index c
in the convention of `CornerPotential`), two half-edges per arc, the four shared sides each named twice.
`FourArcBlock c x`: x is one of the four cells c, c + (1,0), c + (0,1) and c + (1,1) that meet at that corner.
`fourArcLoop_iff` (X1) and `fourArcBlock_iff` (X2) state their meanings (`Iff.rfl`);
`four_arc_half_edges_and_cells_distinct` (X3) proves the eight half-edges and the four cells pairwise different.

**What is proved.** For arbitrary tilings T and T′ and half-edges q and g, K denotes the curve of q in T.
* `curve_is_four_arc_loop_of_complement_on_one_curve` (B; the name and the displayed eight-fold disjunction are those
  of the audit's [6.3]): if (htwo) every cell with a side in K has exactly two sides in K, a side s and its T-mate,
  (hdisj) no half-edge of the curve of g in T′ lies in K, and (hrest) every side outside K of a cell with a side in K
  lies on the curve of g in T′, then some cell c has K equal to the eight half-edges displayed. The disjointness is
  in half-edges only: the two curves can and do meet the same cells.
* `incident_cells_of_four_arc_loop` (C1): for the c of an exact equality K = `FourArcLoop c`, the cells with a side in
  K are exactly the four cells of `FourArcBlock c` (both inclusions).
* `tiles_of_four_arc_loop` (C2): for that c, T is neSw on c and on c + (1,1) and nwSe on c + (1,0) and on c + (0,1).
No finiteness, no agreement of T and T′, no plane theorem, no return datum and no earlier loop hypothesis is used.

**How (B).** Mark exactly K: μ z = 1 when z lies in K and 0 otherwise (a classical case split). K is closed under
`cross`, so μ is a mark of sides; by htwo a cell meeting K has exactly its two sides s and mate s marked, so every
cell sum vanishes (`cell_sum_of_two_marked`, a table over tiles and sides), and Lemma V (`exists_corner_potential`)
gives a potential f. By hdisj μ vanishes on the curve of g in T′, so `potential_constant_on_unmarked_component` puts
the bit o = f (cornerLow g) at both ends of every side of that curve; by hrest these include both ends of every
unmarked side of every cell meeting K. One end w of the side of q carries o + 1 (`fin2_exceptional`). Along K, by
induction on `AlternatingGraph.Connected`, w stays an end: a cross step keeps both ends (`corner_ends_cross`); at a
tile-mate step from z, the corner w of the side of z lies on a second side r of its cell (`other_side_at_end`), and if
r were not the mate of z it would be unmarked (`pair_of_mem`), with both ends o, against f w = o + 1. So every
half-edge of K has w as an end: it lies on `FourArcLoop w` (`fourArcLoop_iff_end`). Conversely three different sides
of one cell have no common end (`side_through_corner_unique`), so the tile-mate step from a loop half-edge in K
reaches the other loop half-edge of its cell; with the four cross steps the eight loop half-edges form one cycle,
followed from q both ways, and all eight lie in K. The physical corner index w is carried, never `Tile.corner`,
whose name of a corner is local to a cell. C1 reads the cells off the eight half-edges; C2 follows the tile-mate step
from one loop half-edge of each block cell, where the other tile would reach a side without the corner c as an end.
`ends_at` (the endpoint table at a pair), `cell_pair_eq`, `halfEdge_eq` and `fin2_succ_ne` are one-line helpers.

**Inherited, not reproved.** From `CornerPotential`: `cornerLow`, `cornerHigh`, `corner_ends_table`,
`corner_ends_cross`, `exists_corner_potential` and `potential_constant_on_unmarked_component`; `Cell`,
`LatticeHalfEdge`, `cross` and `cross_involutive` (`Lattice`); `Tile`, `Tile.mate`, `Tile.mate_ne` and
`Tile.mate_involutive` (`TruchetTiles`); `Configuration`, `Configuration.internal` and `Configuration.CurveConnected`
(`TilingConnectivity`) with the constructors of `AlternatingGraph.Connected`; `Side` and `HalfEdge` (`Matching`);
from Lean's core library `ite_eq_left`, `ite_eq_right`, `Prod.ext`, `Prod.mk.inj`, `Prod.mk.injEq`, `Or.comm` and
`congrArg`, with the tactics `decide` for the tables, `omega` for integer arithmetic and `simp` with its default set
(no lemma named) for the list facts of X3.

**General and conditional.** The theorems hold for arbitrary tilings under the displayed hypotheses. Nothing here
asserts that a configuration satisfying them exists, and nothing concerns turmites, laps or returns; the application
at gap three is in the sibling module `GapThree`. Still open, and outside this module: question (E) of the audit,
whether every support curve at gap three has an incident cell with even symbol.
-/

namespace TurmiteLean.Highways.PlateauFourArcReduction

/-- The eight half-edges of the four tile arcs about the north-east corner of the cell `c`. -/
def FourArcLoop (c : Cell) (z : LatticeHalfEdge) : Prop :=
  z = ⟨c, .north⟩ ∨ z = ⟨c, .east⟩ ∨ z = ⟨(c.1 + 1, c.2), .north⟩ ∨ z = ⟨(c.1 + 1, c.2), .west⟩ ∨
    z = ⟨(c.1, c.2 + 1), .south⟩ ∨ z = ⟨(c.1, c.2 + 1), .east⟩ ∨
    z = ⟨(c.1 + 1, c.2 + 1), .south⟩ ∨ z = ⟨(c.1 + 1, c.2 + 1), .west⟩

/-- The four cells at the north-east corner of the cell `c`. -/
def FourArcBlock (c x : Cell) : Prop :=
  x = c ∨ x = (c.1 + 1, c.2) ∨ x = (c.1, c.2 + 1) ∨ x = (c.1 + 1, c.2 + 1)

/-- **The meaning of `FourArcLoop`.** A half-edge lies on the four-arc loop about the north-east corner of `c` exactly
when it is ⟨c, north⟩, ⟨c, east⟩, the north or west half-edge of the cell east of `c`, the south or east half-edge of
the cell north of `c`, or the south or west half-edge of the cell north-east of `c`. -/
theorem fourArcLoop_iff (c : Cell) (z : LatticeHalfEdge) :
    FourArcLoop c z ↔ (z = ⟨c, .north⟩ ∨ z = ⟨c, .east⟩ ∨ z = ⟨(c.1 + 1, c.2), .north⟩ ∨
      z = ⟨(c.1 + 1, c.2), .west⟩ ∨ z = ⟨(c.1, c.2 + 1), .south⟩ ∨ z = ⟨(c.1, c.2 + 1), .east⟩ ∨
      z = ⟨(c.1 + 1, c.2 + 1), .south⟩ ∨ z = ⟨(c.1 + 1, c.2 + 1), .west⟩) :=
  Iff.rfl

/-- **The meaning of `FourArcBlock`.** A cell lies in the block at the north-east corner of `c` exactly when it is `c`,
the cell east of `c`, the cell north of `c` or the cell north-east of `c`. -/
theorem fourArcBlock_iff (c x : Cell) :
    FourArcBlock c x ↔ (x = c ∨ x = (c.1 + 1, c.2) ∨ x = (c.1, c.2 + 1) ∨ x = (c.1 + 1, c.2 + 1)) :=
  Iff.rfl

/-- **Eight half-edges and four cells.** The eight half-edges of the four-arc loop about the north-east corner of `c`
are pairwise different, and so are the four cells of its block. -/
theorem four_arc_half_edges_and_cells_distinct (c : Cell) :
    ([⟨c, .north⟩, ⟨c, .east⟩, ⟨(c.1 + 1, c.2), .north⟩, ⟨(c.1 + 1, c.2), .west⟩, ⟨(c.1, c.2 + 1), .south⟩,
        ⟨(c.1, c.2 + 1), .east⟩, ⟨(c.1 + 1, c.2 + 1), .south⟩, ⟨(c.1 + 1, c.2 + 1), .west⟩] :
        List LatticeHalfEdge).Nodup ∧
      ([c, (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)] : List Cell).Nodup := by
  obtain ⟨c₁, c₂⟩ := c
  refine ⟨?_, ?_⟩ <;> simp <;> omega

/-- The endpoint table at the cell (a, d), with its coordinates written out. -/
private theorem ends_at (a d : Int) :
    (cornerLow ⟨(a, d), .north⟩ = (a - 1, d) ∧ cornerHigh ⟨(a, d), .north⟩ = (a, d)) ∧
      (cornerLow ⟨(a, d), .east⟩ = (a, d - 1) ∧ cornerHigh ⟨(a, d), .east⟩ = (a, d)) ∧
      (cornerLow ⟨(a, d), .south⟩ = (a - 1, d - 1) ∧ cornerHigh ⟨(a, d), .south⟩ = (a, d - 1)) ∧
      (cornerLow ⟨(a, d), .west⟩ = (a - 1, d - 1) ∧ cornerHigh ⟨(a, d), .west⟩ = (a - 1, d)) :=
  corner_ends_table (a, d)

/-- Two integer pairs with equal entries are equal. -/
private theorem cell_pair_eq {a b c d : Int} (h₁ : a = c) (h₂ : b = d) : ((a, b) : Cell) = (c, d) := by
  rw [h₁, h₂]

/-- Equal cells give equal half-edges on one side. -/
private theorem halfEdge_eq {x y : Cell} {s : Side} (h : x = y) : (⟨x, s⟩ : LatticeHalfEdge) = ⟨y, s⟩ := by
  rw [h]

/-- A half-edge lies on the loop about the corner `c` exactly when `c` is an end of its side. -/
private theorem fourArcLoop_iff_end (c : Cell) (z : LatticeHalfEdge) :
    FourArcLoop c z ↔ (cornerLow z = c ∨ cornerHigh z = c) := by
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h <;> subst h
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (Prod.ext (show c.1 + 1 - 1 = c.1 by omega) rfl)
    · exact Or.inr (Prod.ext (show c.1 + 1 - 1 = c.1 by omega) rfl)
    · exact Or.inr (Prod.ext rfl (show c.2 + 1 - 1 = c.2 by omega))
    · exact Or.inl (Prod.ext rfl (show c.2 + 1 - 1 = c.2 by omega))
    · exact Or.inl (Prod.ext (show c.1 + 1 - 1 = c.1 by omega) (show c.2 + 1 - 1 = c.2 by omega))
    · exact Or.inl (Prod.ext (show c.1 + 1 - 1 = c.1 by omega) (show c.2 + 1 - 1 = c.2 by omega))
  · intro h
    obtain ⟨c₁, c₂⟩ := c
    obtain ⟨⟨a, d⟩, s⟩ := z
    obtain ⟨⟨eNl, eNh⟩, ⟨eEl, eEh⟩, ⟨eSl, eSh⟩, ⟨eWl, eWh⟩⟩ := ends_at a d
    cases s
    · rw [eNl, eNh] at h
      rcases h with h | h <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      · show _ ∨ _ ∨ (⟨(a, d), .north⟩ : LatticeHalfEdge) = ⟨(c₁ + 1, c₂), .north⟩ ∨ _
        exact Or.inr (Or.inr (Or.inl (halfEdge_eq (cell_pair_eq (by omega) h₂))))
      · show (⟨(a, d), .north⟩ : LatticeHalfEdge) = ⟨(c₁, c₂), .north⟩ ∨ _
        exact Or.inl (halfEdge_eq (cell_pair_eq h₁ h₂))
    · rw [eEl, eEh] at h
      rcases h with h | h <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      · show _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ (⟨(a, d), .east⟩ : LatticeHalfEdge) = ⟨(c₁, c₂ + 1), .east⟩ ∨ _
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (halfEdge_eq (cell_pair_eq h₁ (by omega))))))))
      · show _ ∨ (⟨(a, d), .east⟩ : LatticeHalfEdge) = ⟨(c₁, c₂), .east⟩ ∨ _
        exact Or.inr (Or.inl (halfEdge_eq (cell_pair_eq h₁ h₂)))
    · rw [eSl, eSh] at h
      rcases h with h | h <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      · show _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ (⟨(a, d), .south⟩ : LatticeHalfEdge) = ⟨(c₁ + 1, c₂ + 1), .south⟩ ∨ _
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (halfEdge_eq (cell_pair_eq (by omega) (by omega)))))))))
      · show _ ∨ _ ∨ _ ∨ _ ∨ (⟨(a, d), .south⟩ : LatticeHalfEdge) = ⟨(c₁, c₂ + 1), .south⟩ ∨ _
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (halfEdge_eq (cell_pair_eq h₁ (by omega)))))))
    · rw [eWl, eWh] at h
      rcases h with h | h <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      · show _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ (⟨(a, d), .west⟩ : LatticeHalfEdge) = ⟨(c₁ + 1, c₂ + 1), .west⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (halfEdge_eq (cell_pair_eq (by omega) (by omega)))))))))
      · show _ ∨ _ ∨ _ ∨ (⟨(a, d), .west⟩ : LatticeHalfEdge) = ⟨(c₁ + 1, c₂), .west⟩ ∨ _
        exact Or.inr (Or.inr (Or.inr (Or.inl (halfEdge_eq (cell_pair_eq (by omega) h₂)))))

/-- A side equal to `s₀` or its mate makes the pair of `s₀` and its mate the pair of that side and its mate. -/
private theorem pair_of_mem (t : Tile) (s₀ s : Side) (h : s = s₀ ∨ s = t.mate s₀) (r : Side) :
    (r = s₀ ∨ r = t.mate s₀) ↔ (r = s ∨ r = t.mate s) := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · rw [Tile.mate_involutive]
    exact Or.comm

/-- Every end of a side of a cell is an end of a second side of that cell (a table over sides). -/
private theorem other_side_at_end (x : Cell) (s : Side) (w : Cell)
    (hw : cornerLow ⟨x, s⟩ = w ∨ cornerHigh ⟨x, s⟩ = w) :
    ∃ r : Side, r ≠ s ∧ (cornerLow ⟨x, r⟩ = w ∨ cornerHigh ⟨x, r⟩ = w) := by
  cases s <;> rcases hw with rfl | rfl
  · exact ⟨.west, by decide, Or.inr rfl⟩
  · exact ⟨.east, by decide, Or.inr rfl⟩
  · exact ⟨.south, by decide, Or.inr rfl⟩
  · exact ⟨.north, by decide, Or.inr rfl⟩
  · exact ⟨.west, by decide, Or.inl rfl⟩
  · exact ⟨.east, by decide, Or.inl rfl⟩
  · exact ⟨.south, by decide, Or.inl rfl⟩
  · exact ⟨.north, by decide, Or.inl rfl⟩

/-- Three different sides of one cell have no common end (a table over sides with integer arithmetic). -/
private theorem side_through_corner_unique (x w : Cell) (s r r' : Side) (hr : r ≠ s) (hr' : r' ≠ s)
    (hs : cornerLow ⟨x, s⟩ = w ∨ cornerHigh ⟨x, s⟩ = w)
    (h₁ : cornerLow ⟨x, r⟩ = w ∨ cornerHigh ⟨x, r⟩ = w)
    (h₂ : cornerLow ⟨x, r'⟩ = w ∨ cornerHigh ⟨x, r'⟩ = w) : r = r' := by
  obtain ⟨a, d⟩ := x
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨⟨eNl, eNh⟩, ⟨eEl, eEh⟩, ⟨eSl, eSh⟩, ⟨eWl, eWh⟩⟩ := ends_at a d
  cases s <;> cases r <;> cases r' <;>
    first
    | rfl
    | exact absurd rfl hr
    | exact absurd rfl hr'
    | (exfalso
       simp only [eNl, eNh, eEl, eEh, eSl, eSh, eWl, eWh, Prod.mk.injEq] at hs h₁ h₂
       omega)

/-- A cell with exactly a side `s` and its mate marked has mark sum 0 (a table over tiles and sides). -/
private theorem cell_sum_of_two_marked (t : Tile) (s : Side) (m : Side → Fin 2)
    (hm : ∀ r : Side, m r = if (r = s ∨ r = t.mate s) then 1 else 0) :
    m .north + m .east + m .south + m .west = 0 := by
  rw [hm .north, hm .east, hm .south, hm .west]
  cases t <;> cases s <;> decide

/-- A `Fin 2` table: of two values with sum 1, one is o + 1. -/
private theorem fin2_exceptional (a b o : Fin 2) (h : a + b = 1) : a = o + 1 ∨ b = o + 1 := by
  revert a b o
  decide

/-- A `Fin 2` table: o + 1 differs from o. -/
private theorem fin2_succ_ne (o : Fin 2) : o + 1 ≠ o := by
  revert o
  decide

/-- **A curve whose remaining sides lie on one other curve is a four-arc loop (the tiling-level core of Proposition
A).** Let T and T′ be arbitrary tilings, q and g half-edges, and K the curve of q in T. Suppose that every cell with a
side in K has exactly two sides in K, a side s and its mate in the tile of T (htwo); that no half-edge of the curve of
g in T′ lies in K (hdisj, a disjointness of half-edges); and that every side outside K of a cell with a side in K lies
on the curve of g in T′ (hrest). Then there is a cell c such that K is exactly the eight half-edges ⟨c, north⟩,
⟨c, east⟩, ⟨c + (1,0), north⟩, ⟨c + (1,0), west⟩, ⟨c + (0,1), south⟩, ⟨c + (0,1), east⟩, ⟨c + (1,1), south⟩ and
⟨c + (1,1), west⟩: the four tile arcs about the north-east corner of c. No finiteness, agreement of the tilings or
plane theorem is assumed. -/
theorem curve_is_four_arc_loop_of_complement_on_one_curve (T T' : Configuration) (q g : LatticeHalfEdge)
    (htwo : ∀ x : Cell, (∃ s : Side, T.CurveConnected q ⟨x, s⟩) →
      ∃ s : Side, ∀ s' : Side, (T.CurveConnected q ⟨x, s'⟩ ↔ (s' = s ∨ s' = (T x).mate s)))
    (hdisj : ∀ z : LatticeHalfEdge, T'.CurveConnected g z → ¬ T.CurveConnected q z)
    (hrest : ∀ x : Cell, ∀ s : Side, (∃ s₀ : Side, T.CurveConnected q ⟨x, s₀⟩) →
      ¬ T.CurveConnected q ⟨x, s⟩ → T'.CurveConnected g ⟨x, s⟩) :
    ∃ c : Cell, ∀ z : LatticeHalfEdge, T.CurveConnected q z ↔
      (z = ⟨c, .north⟩ ∨ z = ⟨c, .east⟩ ∨ z = ⟨(c.1 + 1, c.2), .north⟩ ∨ z = ⟨(c.1 + 1, c.2), .west⟩ ∨
        z = ⟨(c.1, c.2 + 1), .south⟩ ∨ z = ⟨(c.1, c.2 + 1), .east⟩ ∨
        z = ⟨(c.1 + 1, c.2 + 1), .south⟩ ∨ z = ⟨(c.1 + 1, c.2 + 1), .west⟩) := by
  classical
  -- (1) the mark of the curve of q, respected by `cross`, with cell sums 0
  obtain ⟨μ, hμ₁, hμ₀⟩ : ∃ μ : LatticeHalfEdge → Fin 2, (∀ z, T.CurveConnected q z → μ z = 1) ∧
      ∀ z, ¬ T.CurveConnected q z → μ z = 0 :=
    ⟨fun z => if T.CurveConnected q z then 1 else 0, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
  have hKcross : ∀ z : LatticeHalfEdge, T.CurveConnected q (cross z) ↔ T.CurveConnected q z := by
    intro z
    constructor
    · intro h
      have h' : T.CurveConnected q (cross (cross z)) := h.segment
      rw [cross_involutive] at h'
      exact h'
    · intro h
      exact h.segment
  have hcross : ∀ z : LatticeHalfEdge, μ (cross z) = μ z := by
    intro z
    by_cases h : T.CurveConnected q z
    · rw [hμ₁ z h, hμ₁ (cross z) ((hKcross z).mpr h)]
    · rw [hμ₀ z h, hμ₀ (cross z) (fun h' => h ((hKcross z).mp h'))]
  have hcell : ∀ x : Cell, μ ⟨x, .north⟩ + μ ⟨x, .east⟩ + μ ⟨x, .south⟩ + μ ⟨x, .west⟩ = 0 := by
    intro x
    by_cases hx : ∃ s : Side, T.CurveConnected q ⟨x, s⟩
    · obtain ⟨s, hs⟩ := htwo x hx
      refine cell_sum_of_two_marked (T x) s (fun r => μ ⟨x, r⟩) (fun r => ?_)
      by_cases hr : r = s ∨ r = (T x).mate s
      · rw [ite_eq_left hr]
        exact hμ₁ _ ((hs r).mpr hr)
      · rw [ite_eq_right hr]
        exact hμ₀ _ (fun h => hr ((hs r).mp h))
    · have hz : ∀ r : Side, μ ⟨x, r⟩ = 0 := fun r => hμ₀ _ (fun h => hx ⟨r, h⟩)
      calc μ ⟨x, .north⟩ + μ ⟨x, .east⟩ + μ ⟨x, .south⟩ + μ ⟨x, .west⟩ = 0 + 0 + 0 + 0 := by
            rw [hz .north, hz .east, hz .south, hz .west]
        _ = 0 := by decide
  -- (2) Lemma V: a potential of the mark
  obtain ⟨f, hf⟩ := exists_corner_potential μ hcross hcell
  -- (3) the ordinary bit o = f (cornerLow g) at both ends of every side of the curve of g in T'
  have hord : ∀ z : LatticeHalfEdge, T'.CurveConnected g z →
      f (cornerLow z) = f (cornerLow g) ∧ f (cornerHigh z) = f (cornerLow g) :=
    potential_constant_on_unmarked_component μ f hf T' g (fun z hz => hμ₀ z (hdisj z hz))
  -- (4) the exceptional end w of the side of q
  obtain ⟨w, hwq, hfw⟩ : ∃ w : Cell, (cornerLow q = w ∨ cornerHigh q = w) ∧ f w = f (cornerLow g) + 1 := by
    have h := hf q
    rw [hμ₁ q (.refl q)] at h
    rcases fin2_exceptional _ _ (f (cornerLow g)) h with h' | h'
    · exact ⟨cornerLow q, Or.inl rfl, h'⟩
    · exact ⟨cornerHigh q, Or.inr rfl, h'⟩
  -- (5) a tile-mate step from a half-edge of K keeps w an end
  have hmate : ∀ y : LatticeHalfEdge, T.CurveConnected q y → (cornerLow y = w ∨ cornerHigh y = w) →
      (cornerLow (T.internal y) = w ∨ cornerHigh (T.internal y) = w) := by
    intro y hy hyw
    obtain ⟨x, s⟩ := y
    have hx : ∃ s₀ : Side, T.CurveConnected q ⟨x, s₀⟩ := ⟨s, hy⟩
    obtain ⟨s₀, hs₀⟩ := htwo x hx
    obtain ⟨r, hrs, hrw⟩ := other_side_at_end x s w hyw
    by_cases hrm : r = (T x).mate s
    · rw [hrm] at hrw
      exact hrw
    · have hnot : ¬ T.CurveConnected q ⟨x, r⟩ := by
        intro h
        rcases (pair_of_mem (T x) s₀ s ((hs₀ s).mp hy) r).mp ((hs₀ r).mp h) with h₁ | h₁
        · exact hrs h₁
        · exact hrm h₁
      obtain ⟨l₁, l₂⟩ := hord _ (hrest x r hx hnot)
      exfalso
      rcases hrw with e | e
      · rw [e] at l₁
        exact fin2_succ_ne _ (hfw.symm.trans l₁)
      · rw [e] at l₂
        exact fin2_succ_ne _ (hfw.symm.trans l₂)
  -- (6) every half-edge of K has w as an end: K lies on the loop about w
  have hinv : ∀ z : LatticeHalfEdge, T.CurveConnected q z → (cornerLow z = w ∨ cornerHigh z = w) := by
    intro z hz
    induction hz with
    | refl => exact hwq
    | @segment y _ ih =>
      obtain ⟨e₁, e₂⟩ := corner_ends_cross y
      show cornerLow (cross y) = w ∨ cornerHigh (cross y) = w
      rw [e₁, e₂]
      exact ih
    | @repairing y hy ih => exact hmate y hy ih
  have hsub : ∀ z : LatticeHalfEdge, T.CurveConnected q z → FourArcLoop w z :=
    fun z hz => (fourArcLoop_iff_end w z).mpr (hinv z hz)
  -- (7) from a loop half-edge in K, the tile-mate step reaches the other loop half-edge of its cell
  have hstep : ∀ (x : Cell) (s s' : Side), s' ≠ s → (cornerLow ⟨x, s⟩ = w ∨ cornerHigh ⟨x, s⟩ = w) →
      (cornerLow ⟨x, s'⟩ = w ∨ cornerHigh ⟨x, s'⟩ = w) → T.CurveConnected q ⟨x, s⟩ →
      T.CurveConnected q ⟨x, s'⟩ := by
    intro x s s' hne hs hs' hK
    have hm : T.CurveConnected q ⟨x, (T x).mate s⟩ := hK.repairing
    have e := side_through_corner_unique x w s ((T x).mate s) s' (Tile.mate_ne (T x) s) hne hs (hinv _ hm) hs'
    rw [← e]
    exact hm
  -- (8) the eight loop half-edges form one cycle of cross and tile-mate steps, and q is one of them
  obtain ⟨c₁, c₂⟩ := w
  have hself : ∀ e : LatticeHalfEdge, q = e → T.CurveConnected q e := by
    intro e h
    subst h
    exact .refl _
  have w₀ := (fourArcLoop_iff_end (c₁, c₂) ⟨(c₁, c₂), .north⟩).mp (Or.inl rfl)
  have w₁ := (fourArcLoop_iff_end (c₁, c₂) ⟨(c₁, c₂), .east⟩).mp (Or.inr (Or.inl rfl))
  have w₂ := (fourArcLoop_iff_end (c₁, c₂) ⟨(c₁ + 1, c₂), .west⟩).mp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have w₃ := (fourArcLoop_iff_end (c₁, c₂) ⟨(c₁ + 1, c₂), .north⟩).mp (Or.inr (Or.inr (Or.inl rfl)))
  have w₄ := (fourArcLoop_iff_end (c₁, c₂) ⟨(c₁ + 1, c₂ + 1), .south⟩).mp
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have w₅ := (fourArcLoop_iff_end (c₁, c₂) ⟨(c₁ + 1, c₂ + 1), .west⟩).mp
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  have w₆ := (fourArcLoop_iff_end (c₁, c₂) ⟨(c₁, c₂ + 1), .east⟩).mp
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have w₇ := (fourArcLoop_iff_end (c₁, c₂) ⟨(c₁, c₂ + 1), .south⟩).mp
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have i₀₁ : T.CurveConnected q ⟨(c₁, c₂), .north⟩ ↔ T.CurveConnected q ⟨(c₁, c₂), .east⟩ :=
    ⟨hstep _ _ _ (by decide) w₀ w₁, hstep _ _ _ (by decide) w₁ w₀⟩
  have i₁₂ : T.CurveConnected q ⟨(c₁, c₂), .east⟩ ↔ T.CurveConnected q ⟨(c₁ + 1, c₂), .west⟩ :=
    (hKcross ⟨(c₁, c₂), .east⟩).symm
  have i₂₃ : T.CurveConnected q ⟨(c₁ + 1, c₂), .west⟩ ↔ T.CurveConnected q ⟨(c₁ + 1, c₂), .north⟩ :=
    ⟨hstep _ _ _ (by decide) w₂ w₃, hstep _ _ _ (by decide) w₃ w₂⟩
  have i₃₄ : T.CurveConnected q ⟨(c₁ + 1, c₂), .north⟩ ↔ T.CurveConnected q ⟨(c₁ + 1, c₂ + 1), .south⟩ :=
    (hKcross ⟨(c₁ + 1, c₂), .north⟩).symm
  have i₄₅ : T.CurveConnected q ⟨(c₁ + 1, c₂ + 1), .south⟩ ↔ T.CurveConnected q ⟨(c₁ + 1, c₂ + 1), .west⟩ :=
    ⟨hstep _ _ _ (by decide) w₄ w₅, hstep _ _ _ (by decide) w₅ w₄⟩
  have i₅₆ : T.CurveConnected q ⟨(c₁ + 1, c₂ + 1), .west⟩ ↔ T.CurveConnected q ⟨(c₁, c₂ + 1), .east⟩ :=
    hKcross ⟨(c₁, c₂ + 1), .east⟩
  have i₆₇ : T.CurveConnected q ⟨(c₁, c₂ + 1), .east⟩ ↔ T.CurveConnected q ⟨(c₁, c₂ + 1), .south⟩ :=
    ⟨hstep _ _ _ (by decide) w₆ w₇, hstep _ _ _ (by decide) w₇ w₆⟩
  have i₇₀ : T.CurveConnected q ⟨(c₁, c₂ + 1), .south⟩ ↔ T.CurveConnected q ⟨(c₁, c₂), .north⟩ :=
    hKcross ⟨(c₁, c₂), .north⟩
  have k₀ : T.CurveConnected q ⟨(c₁, c₂), .north⟩ := by
    rcases hsub q (.refl q) with h | h | h | h | h | h | h | h
    · exact hself _ h
    · exact i₀₁.mpr (hself _ h)
    · exact i₀₁.mpr (i₁₂.mpr (i₂₃.mpr (hself _ h)))
    · exact i₀₁.mpr (i₁₂.mpr (hself _ h))
    · exact i₇₀.mp (hself _ h)
    · exact i₇₀.mp (i₆₇.mp (hself _ h))
    · exact i₇₀.mp (i₆₇.mp (i₅₆.mp (i₄₅.mp (hself _ h))))
    · exact i₇₀.mp (i₆₇.mp (i₅₆.mp (hself _ h)))
  have k₁ := i₀₁.mp k₀
  have k₂ := i₁₂.mp k₁
  have k₃ := i₂₃.mp k₂
  have k₄ := i₃₄.mp k₃
  have k₅ := i₄₅.mp k₄
  have k₆ := i₅₆.mp k₅
  have k₇ := i₆₇.mp k₆
  refine ⟨(c₁, c₂), fun z => ⟨fun hz => hsub z hz, fun hz => ?_⟩⟩
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k₀
  · exact k₁
  · exact k₃
  · exact k₂
  · exact k₇
  · exact k₆
  · exact k₄
  · exact k₅

/-- **The cells of a four-arc loop.** If the curve of `q` in the tiling T is exactly the four-arc loop about the
north-east corner of `c`, then the cells with a side on that curve are exactly the four cells of the block at that
corner: `c`, the cell east of `c`, the cell north of `c` and the cell north-east of `c`. -/
theorem incident_cells_of_four_arc_loop (T : Configuration) (q : LatticeHalfEdge) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, T.CurveConnected q z ↔ FourArcLoop c z) (x : Cell) :
    (∃ s : Side, T.CurveConnected q ⟨x, s⟩) ↔ FourArcBlock c x := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h
    rcases (hK _).mp hs with h | h | h | h | h | h | h | h
    · exact Or.inl (congrArg HalfEdge.cell h)
    · exact Or.inl (congrArg HalfEdge.cell h)
    · exact Or.inr (Or.inl (congrArg HalfEdge.cell h))
    · exact Or.inr (Or.inl (congrArg HalfEdge.cell h))
    · exact Or.inr (Or.inr (Or.inl (congrArg HalfEdge.cell h)))
    · exact Or.inr (Or.inr (Or.inl (congrArg HalfEdge.cell h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg HalfEdge.cell h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg HalfEdge.cell h)))
  · intro h
    rcases h with h | h | h | h <;> subst h
    · exact ⟨.north, (hK _).mpr (Or.inl rfl)⟩
    · exact ⟨.north, (hK _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨.south, (hK _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
    · exact ⟨.south, (hK _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩

/-- **The tiles of a four-arc loop.** If the curve of `q` in the tiling T is exactly the four-arc loop about the
north-east corner of `c`, then T has the tile neSw on `c` and on the cell north-east of `c`, and the tile nwSe on the
cell east of `c` and on the cell north of `c`. -/
theorem tiles_of_four_arc_loop (T : Configuration) (q : LatticeHalfEdge) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, T.CurveConnected q z ↔ FourArcLoop c z) :
    T c = .neSw ∧ T (c.1 + 1, c.2 + 1) = .neSw ∧ T (c.1 + 1, c.2) = .nwSe ∧ T (c.1, c.2 + 1) = .nwSe := by
  have hm : ∀ (x : Cell) (s : Side), FourArcLoop c ⟨x, s⟩ →
      cornerLow ⟨x, (T x).mate s⟩ = c ∨ cornerHigh ⟨x, (T x).mate s⟩ = c := by
    intro x s h
    have hK' : T.CurveConnected q ⟨x, (T x).mate s⟩ := ((hK _).mpr h).repairing
    exact (fourArcLoop_iff_end c _).mp ((hK _).mp hK')
  obtain ⟨c₁, c₂⟩ := c
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hm (c₁, c₂) .north (Or.inl rfl)
    revert h
    cases T (c₁, c₂)
    · intro _
      rfl
    · intro h
      exfalso
      change ((c₁ - 1, c₂ - 1) : Cell) = (c₁, c₂) ∨ ((c₁ - 1, c₂) : Cell) = (c₁, c₂) at h
      rcases h with h | h <;> have := (Prod.mk.inj h).1 <;> omega
  · show T (c₁ + 1, c₂ + 1) = .neSw
    have h := hm (c₁ + 1, c₂ + 1) .south (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    revert h
    cases T (c₁ + 1, c₂ + 1)
    · intro _
      rfl
    · intro h
      exfalso
      change ((c₁ + 1, c₂ + 1 - 1) : Cell) = (c₁, c₂) ∨ ((c₁ + 1, c₂ + 1) : Cell) = (c₁, c₂) at h
      rcases h with h | h <;> have := (Prod.mk.inj h).1 <;> omega
  · show T (c₁ + 1, c₂) = .nwSe
    have h := hm (c₁ + 1, c₂) .north (Or.inr (Or.inr (Or.inl rfl)))
    revert h
    cases T (c₁ + 1, c₂)
    · intro h
      exfalso
      change ((c₁ + 1, c₂ - 1) : Cell) = (c₁, c₂) ∨ ((c₁ + 1, c₂) : Cell) = (c₁, c₂) at h
      rcases h with h | h <;> have := (Prod.mk.inj h).1 <;> omega
    · intro _
      rfl
  · show T (c₁, c₂ + 1) = .nwSe
    have h := hm (c₁, c₂ + 1) .south (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    revert h
    cases T (c₁, c₂ + 1)
    · intro h
      exfalso
      change ((c₁ - 1, c₂ + 1 - 1) : Cell) = (c₁, c₂) ∨ ((c₁ - 1, c₂ + 1) : Cell) = (c₁, c₂) at h
      rcases h with h | h <;> have := (Prod.mk.inj h).1 <;> omega
    · intro _
      rfl

#print axioms fourArcLoop_iff
#print axioms fourArcBlock_iff
#print axioms four_arc_half_edges_and_cells_distinct
#print axioms curve_is_four_arc_loop_of_complement_on_one_curve
#print axioms incident_cells_of_four_arc_loop
#print axioms tiles_of_four_arc_loop

end TurmiteLean.Highways.PlateauFourArcReduction
