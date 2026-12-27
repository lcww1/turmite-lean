import TurmiteLean.SegmentExtraction
import TurmiteLean.TruchetOrientation

/-!
# Exact visit counts of the exterior first-return paths at gap three: no repetition within a first return (new module)

New in the M2 milestone of 2026-12-17 on the exact visit counts of the exterior first-return paths at gap three. It
formalises the first half of step 5b of §6.6 of the report `docs/m2_exterior_matching_report.md` (the states of a first
return are pairwise different, and a path passes each tile arc at most once), paper reasoning until this module. It
imports `TurmiteLean.SegmentExtraction` and `TurmiteLean.TruchetOrientation` only: nothing of the return theory (no lap,
history label or gap). It changes no existing module.

**Conventions.** T is an arbitrary tiling, F an arbitrary cutting set (`ExchangedCells`) and p, p′ ports of F. The
states of the path from p are `SegmentExtraction.trajectory T (F.global p) k`: state zero is `cross (F.global p)`, the
cross partner of the start half-edge, and the next state is `cross (T.internal ·)`. For a first return of length n
(`SegmentExtraction.FirstReturn T F p p′ n`) the counted indices are the k < n; the state at n is the returning
half-edge in F and is not counted. One index k stands for one tile arc, the arc from its state to the tile mate
`T.internal` of that state. No state is assumed to be an entry side.

**What is proved.** For every T, g and k the state at k has the entry status opposite to that of g
(`trajectory_entry`, A1), so no state is the tile mate of a state of the same trajectory, at the same index or another
(`trajectory_ne_internal`, A2). For every first return of length n: two indices below n with equal states are equal
(`firstReturn_states_injective`, A3); two indices below n whose arcs share a half-edge, as state or as tile mate, are
equal (`firstReturn_arc_index_unique`, A4); two different indices below n at one cell lie on different arcs of that
cell, their sides being neither equal nor tile mates (`firstReturn_same_cell_different_arcs`, A5); and n = 0 exactly
when the cross partner of the start half-edge has its cell in F (`firstReturn_length_zero_iff`, A6). A cell may be
visited twice by one path, on its two different arcs.

**How.** A1: `power_entry` along the alternating steps and `cross_entry` at state zero. A2: a tile mate reverses the
entry status (`internal_entry`), so it differs from every state. A3: for a < d < n with equal states, advancing both by
n − d steps (`AlternatingGraph.power_add`) puts the state at a + (n − d) < n on the returning half-edge, whose cell lies
in F, against the first-return clause (the helper `no_repetition_of_lt`). A4 combines A2, A3 and
`internal_involutive`. A5: equal sides would make the two states equal (A3), a side that is the tile mate would make
one state the mate of the other (A2); the helper `halfEdge_eq` assembles a half-edge from its cell and side. A6: for
n = 0 state zero is the returning half-edge; for n > 0 the first-return clause at index zero excludes F.

**Inherited, not reproved.** `trajectory` and `FirstReturn` (`SegmentExtraction`); `isEntry`, `cross_entry`,
`internal_entry` and `power_entry` (`TruchetOrientation`); `AlternatingGraph.power_add` (`OrbitCorrespondence`);
`Configuration.internal` and `Configuration.internal_involutive` (`TilingConnectivity`); `ExchangedCells`, `Contains`,
`Port` and `global` (`ExchangedCells`); `cross` (`Lattice`); from Lean's core library `Nat.lt_trichotomy`,
`Nat.eq_zero_or_pos`, `Nat.sub_add_cancel` and `Nat.le_of_lt`, with `omega` for index arithmetic and `decide` on the
two Boolean values.

**General.** These statements hold for every tiling and every cutting set: no turmite, lap or return hypothesis enters.
Nothing here asserts that a configuration with given properties exists.
-/

namespace TurmiteLean.Highways.PlateauExteriorPathVisits

/-- **Entry status along a trajectory.** For every tiling T, half-edge g and index k, the state at k of the
trajectory from g, which starts at the cross partner of g, has the entry status opposite to that of g. -/
theorem trajectory_entry (T : Configuration) (g : LatticeHalfEdge) (k : Nat) :
    TruchetOrientation.isEntry (SegmentExtraction.trajectory T g k) = !(TruchetOrientation.isEntry g) :=
  (TruchetOrientation.power_entry T k (cross g)).trans (TruchetOrientation.cross_entry g)

/-- **No state is the tile mate of a state.** For every tiling T, half-edge g and indices a and d, equal or not, the
state at a of the trajectory from g differs from the tile mate of the state at d. -/
theorem trajectory_ne_internal (T : Configuration) (g : LatticeHalfEdge) (a d : Nat) :
    SegmentExtraction.trajectory T g a ≠ T.internal (SegmentExtraction.trajectory T g d) := by
  intro he
  have hs := trajectory_entry T g a
  rw [he, TruchetOrientation.internal_entry, trajectory_entry] at hs
  revert hs
  cases TruchetOrientation.isEntry g <;> decide

/-- A repetition at a < d < n would put the state at a + (n − d) on the returning half-edge before the return. -/
private theorem no_repetition_of_lt (T : Configuration) (F : ExchangedCells) (p p' : F.Port) (n : Nat)
    (h : SegmentExtraction.FirstReturn T F p p' n) (a d : Nat) (had : a < d) (hd : d < n)
    (he : SegmentExtraction.trajectory T (F.global p) a = SegmentExtraction.trajectory T (F.global p) d) : False := by
  have hreturn : SegmentExtraction.trajectory T (F.global p) (n - d + a) = F.global p' := by
    show T.curveGraph.power (n - d + a) (cross (F.global p)) = F.global p'
    have hpow : T.curveGraph.power a (cross (F.global p)) = T.curveGraph.power d (cross (F.global p)) := he
    rw [T.curveGraph.power_add, hpow, ← T.curveGraph.power_add, Nat.sub_add_cancel (Nat.le_of_lt hd)]
    exact h.1
  apply h.2 (n - d + a) (by omega)
  rw [hreturn]
  exact p'.cell.property

/-- **No repetition within a first return.** For every tiling T, cutting set F and first return of length n from the
port p, two indices below n at which the path has the same state are equal. -/
theorem firstReturn_states_injective (T : Configuration) (F : ExchangedCells) (p p' : F.Port) (n : Nat)
    (h : SegmentExtraction.FirstReturn T F p p' n) (a d : Nat) (ha : a < n) (hd : d < n)
    (he : SegmentExtraction.trajectory T (F.global p) a = SegmentExtraction.trajectory T (F.global p) d) :
    a = d := by
  rcases Nat.lt_trichotomy a d with had | had | had
  · exact (no_repetition_of_lt T F p p' n h a d had hd he).elim
  · exact had
  · exact (no_repetition_of_lt T F p p' n h d a had ha he.symm).elim

/-- **One arc, one index.** For every tiling T, cutting set F and first return of length n from the port p: if a
half-edge z is the state or the tile mate of the state at a, and also the state or the tile mate of the state at d,
with a and d below n, then a = d. -/
theorem firstReturn_arc_index_unique (T : Configuration) (F : ExchangedCells) (p p' : F.Port) (n : Nat)
    (h : SegmentExtraction.FirstReturn T F p p' n) (a d : Nat) (ha : a < n) (hd : d < n) (z : LatticeHalfEdge)
    (hza : z = SegmentExtraction.trajectory T (F.global p) a ∨
      z = T.internal (SegmentExtraction.trajectory T (F.global p) a))
    (hzd : z = SegmentExtraction.trajectory T (F.global p) d ∨
      z = T.internal (SegmentExtraction.trajectory T (F.global p) d)) :
    a = d := by
  rcases hza with rfl | rfl <;> rcases hzd with hzd | hzd
  · exact firstReturn_states_injective T F p p' n h a d ha hd hzd
  · exact absurd hzd (trajectory_ne_internal T (F.global p) a d)
  · exact absurd hzd.symm (trajectory_ne_internal T (F.global p) d a)
  · have hstates := congrArg T.internal hzd
    rw [Configuration.internal_involutive, Configuration.internal_involutive] at hstates
    exact firstReturn_states_injective T F p p' n h a d ha hd hstates

/-- A half-edge is determined by its cell and its side. -/
private theorem halfEdge_eq {r r' : LatticeHalfEdge} (hc : r.cell = r'.cell) (hs : r.side = r'.side) : r = r' := by
  obtain ⟨c, s⟩ := r
  obtain ⟨c', s'⟩ := r'
  change c = c' at hc
  change s = s' at hs
  subst hc
  subst hs
  rfl

/-- **Two visits to one cell lie on different arcs.** For every tiling T, cutting set F and first return of length n
from the port p: if two different indices below n have their states at the same cell, the side of the second state is
neither the side of the first nor the tile mate of that side. -/
theorem firstReturn_same_cell_different_arcs (T : Configuration) (F : ExchangedCells) (p p' : F.Port) (n : Nat)
    (h : SegmentExtraction.FirstReturn T F p p' n) (a d : Nat) (ha : a < n) (hd : d < n) (had : a ≠ d)
    (hc : (SegmentExtraction.trajectory T (F.global p) a).cell = (SegmentExtraction.trajectory T (F.global p) d).cell) :
    (SegmentExtraction.trajectory T (F.global p) d).side ≠ (SegmentExtraction.trajectory T (F.global p) a).side ∧
      (SegmentExtraction.trajectory T (F.global p) d).side ≠
        (T (SegmentExtraction.trajectory T (F.global p) a).cell).mate
          (SegmentExtraction.trajectory T (F.global p) a).side := by
  refine ⟨fun hs => had (firstReturn_states_injective T F p p' n h a d ha hd (halfEdge_eq hc hs.symm)), fun hs => ?_⟩
  exact trajectory_ne_internal T (F.global p) d a (halfEdge_eq hc.symm hs)

/-- **Empty first returns.** For every tiling T, cutting set F and first return of length n from the port p: n = 0
exactly when the cross partner of the start half-edge has its cell in F. -/
theorem firstReturn_length_zero_iff (T : Configuration) (F : ExchangedCells) (p p' : F.Port) (n : Nat)
    (h : SegmentExtraction.FirstReturn T F p p' n) : n = 0 ↔ F.Contains (cross (F.global p)).cell := by
  constructor
  · intro hn
    subst hn
    have h0 : cross (F.global p) = F.global p' := h.1
    rw [h0]
    exact p'.cell.property
  · intro hin
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact h0
    · exact absurd hin (h.2 0 hpos)

#print axioms trajectory_entry
#print axioms trajectory_ne_internal
#print axioms firstReturn_states_injective
#print axioms firstReturn_arc_index_unique
#print axioms firstReturn_same_cell_different_arcs
#print axioms firstReturn_length_zero_iff

end TurmiteLean.Highways.PlateauExteriorPathVisits
