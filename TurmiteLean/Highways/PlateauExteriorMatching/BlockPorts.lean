import TurmiteLean.ExchangedCells
import TurmiteLean.Highways.PlateauFourArcReduction.FourArcLoop

/-!
# The exterior matchings at gap three: the block of four cells, its eight boundary ports and the pairings P and Q (new module)

New in the M2 milestone of 2026-12-17 on the exterior first-return matchings at gap three. It fixes the geometry of
paragraph [3.1] of the paper audit `docs/m2_all_odd_support_curve_four_arc_audit.md` and of §6 (i.5) of the report
`docs/m2_four_arc_reduction_report.md`, paper conventions until this module. It imports
`TurmiteLean.Highways.PlateauFourArcReduction.FourArcLoop` and, from the library, `TurmiteLean.ExchangedCells`; nothing
of the return theory. It changes no existing module.

**Definitions (new, transparent).** For a cell c write e = c + (1,0), n = c + (0,1) and d = c + (1,1).
`blockCells c` is the cutting set [c, e, n, d] for segment extraction (an `ExchangedCells`); nothing says that a lap
exchanges exactly these cells. `boundaryHalfEdge c i` is the i-th of the eight outward half-edges of the block,
clockwise from the left half of the top side, and `boundaryPort c i` is the same half-edge as a labelled port of the
block, whose image under `global` is that half-edge. Index i is the audit's subscript i + 1:

    index   0           1           2          3          4           5           6          7
    audit   a₁          a₂          a₃         a₄         a₅          a₆          a₇         a₈
    port    ⟨n,north⟩   ⟨d,north⟩   ⟨d,east⟩   ⟨e,east⟩   ⟨e,south⟩   ⟨c,south⟩   ⟨c,west⟩   ⟨n,west⟩

`pairP` is the audit's P = (12)(34)(56)(78), on the indices (0 1)(2 3)(4 5)(6 7); `pairQ` is Q = (23)(45)(67)(81),
on the indices (1 2)(3 4)(5 6)(7 0): the pair (81) is the wraparound pair 7, 0.

**What is proved.** `blockCells_contains_iff` (A1): membership in the cutting set is `FourArcBlock c`.
`boundaryHalfEdge_table` (A2) displays the eight half-edges; `boundaryHalfEdge_cell_mem` (A3) puts their cells in the
block; `boundaryPort_global` (A4) gives `global (boundaryPort c i) = boundaryHalfEdge c i`; `pairP_pairQ_table` (A5)
and `pairP_pairQ_perfect` (A6) display P and Q and show them fixed-point-free involutions with no common pair;
`boundaryPort_injective` (A7): the eight ports are distinct. Of the sixteen ports of the block, the eight boundary
ports are exactly those whose cross partner has its cell outside the block (`boundaryPort_iff_cross_outside`, A8),
and the other eight are exactly those whose half-edge lies on `FourArcLoop c` (`not_boundaryPort_iff_fourArcLoop`,
A9, and `fourArcLoop_iff_inner_port`, A10). The two half-edges of a physical side stay distinct objects throughout.

**How.** Every finite check runs over the eight indices through `fin8_cases`, with the displayed tables
`boundaryHalfEdge_table` and `boundary_cross_table` (each by `rfl`) as rewriting rules and `omega` for the integer
coordinates. `boundaryHalfEdge_injective` compares the 64 pairs of indices; `port_cases` sorts the sixteen ports into
the eight boundary ports and the eight half-edges of the loop; `boundaryHalfEdge_not_loop`, `boundary_cross_outside`,
`loop_cross_inside` and `loop_cell_mem` (the last two one case per half-edge of the loop) are the four separations
behind A8 to A10.

**Inherited, not reproved.** `ExchangedCells`, `ExchangedCells.Contains`, `ExchangedCells.Port`,
`ExchangedCells.global` and `ExchangedCells.global_injective` (`ExchangedCells`); `FourArcLoop`, `FourArcBlock`,
`fourArcBlock_iff` and `four_arc_half_edges_and_cells_distinct` (`PlateauFourArcReduction.FourArcLoop`); `Cell`,
`LatticeHalfEdge`, `cross` and `neighbour` (`Lattice`); `HalfEdge` and `Side` (`Matching`); from Lean's core library
`List.mem_cons`, `List.mem_cons_self`, `List.mem_cons_of_mem`, `List.not_mem_nil`, `or_false`, `and_false`,
`Prod.ext`, `Prod.ext_iff`, `Int.add_sub_cancel`, `HalfEdge.mk.injEq` (generated with the structure) and the
simplification procedure `reduceCtorEq`, with `decide` for the tables of P and Q and `omega` for integer arithmetic.

**General.** These are statements about an arbitrary cell and arbitrary half-edges: no tiling, turmite, lap or
return hypothesis. Nothing here asserts that a configuration with given properties exists. Still open, and outside
this module: question (E) of the audit, whether every support curve at gap three has an incident cell with even
symbol, and P3.
-/

namespace TurmiteLean.Highways.PlateauExteriorMatching
open PlateauFourArcReduction

/-- The four cells at the north-east corner of the cell `c`, as a finite cell set for segment extraction. It is a
cutting set; no claim is made that a lap exchanges exactly these cells. -/
def blockCells (c : Cell) : ExchangedCells where
  cells := [c, (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)]
  nodup := (four_arc_half_edges_and_cells_distinct c).2

/-- The eight outward half-edges of the block of `c`, clockwise from the left half of the top side: index i is the
port written with subscript i + 1 in the audit. -/
def boundaryHalfEdge (c : Cell) : Fin 8 → LatticeHalfEdge
  | 0 => ⟨(c.1, c.2 + 1), .north⟩
  | 1 => ⟨(c.1 + 1, c.2 + 1), .north⟩
  | 2 => ⟨(c.1 + 1, c.2 + 1), .east⟩
  | 3 => ⟨(c.1 + 1, c.2), .east⟩
  | 4 => ⟨(c.1 + 1, c.2), .south⟩
  | 5 => ⟨c, .south⟩
  | 6 => ⟨c, .west⟩
  | 7 => ⟨(c.1, c.2 + 1), .west⟩

/-- A statement about the eight indices holds when it holds at 0, 1, ..., 7. -/
private theorem fin8_cases (P : Fin 8 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) : ∀ i : Fin 8, P i := by
  intro i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact absurd hn (by omega)

/-- **The cells of the eight boundary half-edges.** The cell of each of the eight half-edges `boundaryHalfEdge c i`
lies in the block of `c`. -/
theorem boundaryHalfEdge_cell_mem (c : Cell) (i : Fin 8) : (blockCells c).Contains (boundaryHalfEdge c i).cell := by
  revert i
  apply fin8_cases
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The boundary port with index `i`: the half-edge `boundaryHalfEdge c i` as a port of the block. -/
def boundaryPort (c : Cell) (i : Fin 8) : (blockCells c).Port :=
  ⟨⟨(boundaryHalfEdge c i).cell, boundaryHalfEdge_cell_mem c i⟩, (boundaryHalfEdge c i).side⟩

/-- The pairing P = (12)(34)(56)(78) of the audit on the indices 0 to 7. -/
def pairP : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6

/-- The pairing Q = (23)(45)(67)(81) of the audit on the indices 0 to 7; the pair (81) is 7, 0. -/
def pairQ : Fin 8 → Fin 8
  | 0 => 7 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 5 | 7 => 0

/-- **The cutting set is the four-arc block.** A cell lies in `blockCells c` exactly when it is one of the four cells
`c`, `c + (1,0)`, `c + (0,1)` and `c + (1,1)` of `FourArcBlock c`. -/
theorem blockCells_contains_iff (c x : Cell) : (blockCells c).Contains x ↔ FourArcBlock c x := by
  show x ∈ [c, (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)] ↔
    (x = c ∨ x = (c.1 + 1, c.2) ∨ x = (c.1, c.2 + 1) ∨ x = (c.1 + 1, c.2 + 1))
  simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- **The boundary order.** The eight half-edges, clockwise from the left half of the top side of the block: the
north and then the east half-edge of `c + (1,1)` after the north half-edge of `c + (0,1)`, the east and south
half-edges of `c + (1,0)`, the south and west half-edges of `c`, and the west half-edge of `c + (0,1)`. -/
theorem boundaryHalfEdge_table (c : Cell) :
    boundaryHalfEdge c 0 = ⟨(c.1, c.2 + 1), .north⟩ ∧ boundaryHalfEdge c 1 = ⟨(c.1 + 1, c.2 + 1), .north⟩ ∧
      boundaryHalfEdge c 2 = ⟨(c.1 + 1, c.2 + 1), .east⟩ ∧ boundaryHalfEdge c 3 = ⟨(c.1 + 1, c.2), .east⟩ ∧
      boundaryHalfEdge c 4 = ⟨(c.1 + 1, c.2), .south⟩ ∧ boundaryHalfEdge c 5 = ⟨c, .south⟩ ∧
      boundaryHalfEdge c 6 = ⟨c, .west⟩ ∧ boundaryHalfEdge c 7 = ⟨(c.1, c.2 + 1), .west⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A boundary port and its half-edge.** The global half-edge of the port `boundaryPort c i` is
`boundaryHalfEdge c i`. -/
theorem boundaryPort_global (c : Cell) (i : Fin 8) :
    (blockCells c).global (boundaryPort c i) = boundaryHalfEdge c i :=
  rfl

/-- **The tables of P and Q.** P pairs 0 with 1, 2 with 3, 4 with 5 and 6 with 7; Q pairs 1 with 2, 3 with 4, 5 with
6 and 7 with 0. -/
theorem pairP_pairQ_table :
    (pairP 0 = 1 ∧ pairP 1 = 0 ∧ pairP 2 = 3 ∧ pairP 3 = 2 ∧ pairP 4 = 5 ∧ pairP 5 = 4 ∧ pairP 6 = 7 ∧
        pairP 7 = 6) ∧
      (pairQ 0 = 7 ∧ pairQ 1 = 2 ∧ pairQ 2 = 1 ∧ pairQ 3 = 4 ∧ pairQ 4 = 3 ∧ pairQ 5 = 6 ∧ pairQ 6 = 5 ∧
        pairQ 7 = 0) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **P and Q are perfect matchings with no common pair.** Each of P and Q is an involution of the eight indices
without fixed point, and P and Q differ at every index. -/
theorem pairP_pairQ_perfect :
    (∀ i : Fin 8, pairP (pairP i) = i ∧ pairP i ≠ i) ∧ (∀ i : Fin 8, pairQ (pairQ i) = i ∧ pairQ i ≠ i) ∧
      (∀ i : Fin 8, pairP i ≠ pairQ i) := by
  decide

/-- Distinct indices give distinct boundary half-edges (the 64 pairs of indices). -/
private theorem boundaryHalfEdge_injective (c : Cell) :
    ∀ i k : Fin 8, boundaryHalfEdge c i = boundaryHalfEdge c k → i = k := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := boundaryHalfEdge_table c
  apply fin8_cases <;> apply fin8_cases <;> intro h <;>
    first
    | rfl
    | (exfalso
       simp only [e0, e1, e2, e3, e4, e5, e6, e7, HalfEdge.mk.injEq, Prod.ext_iff, reduceCtorEq, and_false] at h
         <;> omega)

/-- **The eight ports are distinct.** Two boundary ports of the block of `c` are equal only for equal indices. -/
theorem boundaryPort_injective (c : Cell) (i k : Fin 8) (hik : boundaryPort c i = boundaryPort c k) : i = k :=
  boundaryHalfEdge_injective c i k (congrArg (blockCells c).global hik)

/-- The cross partners of the eight boundary half-edges (a table, by `rfl`). -/
private theorem boundary_cross_table (c : Cell) :
    cross (boundaryHalfEdge c 0) = ⟨(c.1, c.2 + 1 + 1), .south⟩ ∧
      cross (boundaryHalfEdge c 1) = ⟨(c.1 + 1, c.2 + 1 + 1), .south⟩ ∧
      cross (boundaryHalfEdge c 2) = ⟨(c.1 + 1 + 1, c.2 + 1), .west⟩ ∧
      cross (boundaryHalfEdge c 3) = ⟨(c.1 + 1 + 1, c.2), .west⟩ ∧
      cross (boundaryHalfEdge c 4) = ⟨(c.1 + 1, c.2 - 1), .north⟩ ∧
      cross (boundaryHalfEdge c 5) = ⟨(c.1, c.2 - 1), .north⟩ ∧
      cross (boundaryHalfEdge c 6) = ⟨(c.1 - 1, c.2), .east⟩ ∧
      cross (boundaryHalfEdge c 7) = ⟨(c.1 - 1, c.2 + 1), .east⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No boundary half-edge lies on the loop (the 64 comparisons). -/
private theorem boundaryHalfEdge_not_loop (c : Cell) : ∀ i : Fin 8, ¬ FourArcLoop c (boundaryHalfEdge c i) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := boundaryHalfEdge_table c
  apply fin8_cases <;> intro h <;> rcases h with h | h | h | h | h | h | h | h <;>
    simp only [e0, e1, e2, e3, e4, e5, e6, e7, HalfEdge.mk.injEq, Prod.ext_iff, reduceCtorEq, and_false] at h <;>
    omega

/-- The cross partner of a boundary half-edge has its cell outside the block. -/
private theorem boundary_cross_outside (c : Cell) :
    ∀ i : Fin 8, ¬ (blockCells c).Contains (cross (boundaryHalfEdge c i)).cell := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := boundary_cross_table c
  apply fin8_cases <;> intro h <;> rw [blockCells_contains_iff] at h <;>
    simp only [x0, x1, x2, x3, x4, x5, x6, x7, fourArcBlock_iff, Prod.ext_iff] at h <;> omega

/-- The cross partner of a half-edge of the loop has its cell in the block. -/
private theorem loop_cross_inside (c : Cell) (z : LatticeHalfEdge) (hz : FourArcLoop c z) :
    (blockCells c).Contains (cross z).cell := by
  rw [blockCells_contains_iff]
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl (Prod.ext (Int.add_sub_cancel _ _) rfl)
  · exact Or.inl (Prod.ext rfl (Int.add_sub_cancel _ _))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inl (Prod.ext rfl (Int.add_sub_cancel _ _)))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext (Int.add_sub_cancel _ _) rfl)))

/-- A half-edge of the loop has its cell in the block. -/
private theorem loop_cell_mem (c : Cell) (z : LatticeHalfEdge) (hz : FourArcLoop c z) :
    (blockCells c).Contains z.cell := by
  rw [blockCells_contains_iff]
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Every port of the block is a boundary port or has its half-edge on the loop (the sixteen ports). -/
private theorem port_cases (c : Cell) (p : (blockCells c).Port) :
    (∃ i : Fin 8, p = boundaryPort c i) ∨ FourArcLoop c ((blockCells c).global p) := by
  obtain ⟨⟨x, hx⟩, s⟩ := p
  rcases (blockCells_contains_iff c x).mp hx with rfl | rfl | rfl | rfl <;> cases s <;>
    first
    | exact Or.inl ⟨0, (blockCells _).global_injective rfl⟩
    | exact Or.inl ⟨1, (blockCells _).global_injective rfl⟩
    | exact Or.inl ⟨2, (blockCells _).global_injective rfl⟩
    | exact Or.inl ⟨3, (blockCells _).global_injective rfl⟩
    | exact Or.inl ⟨4, (blockCells _).global_injective rfl⟩
    | exact Or.inl ⟨5, (blockCells _).global_injective rfl⟩
    | exact Or.inl ⟨6, (blockCells _).global_injective rfl⟩
    | exact Or.inl ⟨7, (blockCells _).global_injective rfl⟩
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- **The boundary ports are the ports whose cross partner leaves the block.** A port of the block of `c` has the cell
of the cross partner of its half-edge outside the block exactly when it is one of the eight boundary ports. -/
theorem boundaryPort_iff_cross_outside (c : Cell) (p : (blockCells c).Port) :
    ¬ (blockCells c).Contains (cross ((blockCells c).global p)).cell ↔ ∃ i : Fin 8, p = boundaryPort c i := by
  constructor
  · intro h
    rcases port_cases c p with hp | hp
    · exact hp
    · exact absurd (loop_cross_inside c _ hp) h
  · rintro ⟨i, rfl⟩
    exact boundary_cross_outside c i

/-- **The other eight ports are the loop.** A port of the block of `c` is none of the eight boundary ports exactly
when its half-edge lies on the four-arc loop about the north-east corner of `c`. -/
theorem not_boundaryPort_iff_fourArcLoop (c : Cell) (p : (blockCells c).Port) :
    (∀ i : Fin 8, p ≠ boundaryPort c i) ↔ FourArcLoop c ((blockCells c).global p) := by
  constructor
  · intro h
    rcases port_cases c p with ⟨i, hi⟩ | hp
    · exact absurd hi (h i)
    · exact hp
  · intro hp i hi
    subst hi
    exact boundaryHalfEdge_not_loop c i hp

/-- **The loop is the set of inner ports.** A half-edge lies on the four-arc loop about the north-east corner of `c`
exactly when it is the half-edge of a port of the block of `c` that is none of the eight boundary ports. -/
theorem fourArcLoop_iff_inner_port (c : Cell) (z : LatticeHalfEdge) :
    FourArcLoop c z ↔ ∃ p : (blockCells c).Port, (blockCells c).global p = z ∧ ∀ i : Fin 8, p ≠ boundaryPort c i := by
  constructor
  · intro hz
    exact ⟨⟨⟨z.cell, loop_cell_mem c z hz⟩, z.side⟩, rfl, (not_boundaryPort_iff_fourArcLoop c _).mpr hz⟩
  · rintro ⟨p, rfl, hp⟩
    exact (not_boundaryPort_iff_fourArcLoop c p).mp hp

#print axioms blockCells_contains_iff
#print axioms boundaryHalfEdge_table
#print axioms boundaryHalfEdge_cell_mem
#print axioms boundaryPort_global
#print axioms pairP_pairQ_table
#print axioms pairP_pairQ_perfect
#print axioms boundaryPort_injective
#print axioms boundaryPort_iff_cross_outside
#print axioms not_boundaryPort_iff_fourArcLoop
#print axioms fourArcLoop_iff_inner_port

end TurmiteLean.Highways.PlateauExteriorMatching
