import TurmiteLean.SegmentExtraction
import TurmiteLean.Highways.PlateauExteriorMatching.BlockPorts

/-!
# The exterior matchings at gap three: the first-return matching of the block restricted to its eight boundary ports (new module)

New in the M2 milestone of 2026-12-17 on the exterior first-return matchings at gap three. It formalises paragraph
[3.4] of the paper audit `docs/m2_all_odd_support_curve_four_arc_audit.md` and the part of §6 (i.7) of the report
`docs/m2_four_arc_reduction_report.md` that concerns the exterior paths, paper reasoning until this module. It imports
the sibling module `BlockPorts` and, from the library, `TurmiteLean.SegmentExtraction`; nothing of the return theory.
It changes no existing module.

**Setting.** T is an arbitrary tiling, c a cell, F = `blockCells c` its block and hT a proof of
`SegmentExtraction.Terminates T F`. `SegmentExtraction.matching T F hT` is the first-return matching of the sixteen
ports of F: a port p is matched with the port at which the trajectory that starts at the cross partner of p first
re-enters F. Here a port is a labelled half-edge of a block cell, and its global half-edge enters `cross`,
`CurveConnected` and `OnGamma`.

**Definition (new).** `exteriorMatching T c hT`, a perfect matching of the indices 0 to 7, whose mate of i is the
index k with `matching T F hT` sending `boundaryPort c i` to `boundaryPort c k` (`exteriorMatching_spec`). The
existence of k is proved from the first-return construction (`boundary_mate_exists`, from B2), not assumed; the mate
is then chosen (`Classical.choose`) and is unique by A7. Involution and absence of fixed points are inherited from
`matching` (`boundary_mate_involutive`, `boundary_mate_ne`). The symbol E(T, c) of the commission is this matching;
it is not the open question (E).

**What is proved.** For arbitrary T, c and hT: an inner port, one whose half-edge lies on `FourArcLoop c`, returns
immediately, at index 0, through the inner port across its own side, and is matched with it
(`inner_port_immediate_return`, B1); a first return from a boundary port has a positive index and ends at a boundary
port (`boundary_first_return_positive`, B2, without hT); the mate of `boundaryPort c i` is
`boundaryPort c ((exteriorMatching T c hT).mate i)` (B3); the mate of i is k exactly when there is a segment, an
actual first return, from the port i to the port k (`exteriorMatching_mate_iff_segment`, B4), and, for i ≠ k,
exactly when the two half-edges are connected after the inner tile arcs of the block are deleted
(`exteriorMatching_mate_iff_survivingConnected`, B5). The traces of two first returns from boundary ports of distinct
unordered pairs share no half-edge (`boundary_traces_disjoint`, B6), and each trace, endpoints included, is closed
under `cross` (`boundary_trace_cross_iff`, B7); a cell may still be shared by two traces.

**How.** B1: by A9 the port is not a boundary port, so by A8 the cell of its cross partner lies in F; the port there
is the endpoint of the empty segment (`empty_segment`, `empty_segment_endpoint`), and it is not a boundary port, since
its own cross partner is the first port, again in F (A8), so A9 puts it on the loop. B2: at index 0 the trajectory is
the cross partner of a boundary port, outside F (A8); reversed (`firstReturn_symm`), a return that ended at an inner
port would leave F at index 0 through that inner port's cross partner, which lies in F (A8). B4 and B5 combine B3 with
`segment_endpoint_iff` and `surviving_ports_iff` and the injectivity A7. B6: a common half-edge would make the two
start half-edges surviving-connected (`firstReturn_trace_iff`, `surviving_trans`, `surviving_symm`), so the second
start port would be an end of the first return (`firstReturn_two_ports`). B7 is `onTrace_cross` both ways.

**Inherited, not reproved.** `trajectory`, `FirstReturn`, `Segment`, `Terminates`, `endpoint_segment`,
`segment_endpoint_iff`, `firstReturn_symm`, `SurvivingConnected`, `surviving_trans`, `surviving_symm`, `OnTrace`,
`onTrace_cross`, `firstReturn_trace_iff`, `firstReturn_two_ports`, `matching`, `surviving_ports_iff`, `empty_segment`
and `empty_segment_endpoint` (`SegmentExtraction`); `PerfectMatching` (`Matching`); `cross_involutive` (`Lattice`);
A4, A7, A8 and A9 (`BlockPorts`); from Lean's core library `Classical.choose`, `Classical.choose_spec`,
`Classical.byContradiction` and `Nat.eq_zero_or_pos`.

**General.** No turmite, lap or return hypothesis: these statements hold for every tiling with `Terminates`.
Nothing here asserts that a configuration with given properties exists. Still open, and outside this module: question
(E) of the audit and P3.
-/

namespace TurmiteLean.Highways.PlateauExteriorMatching
open PlateauFourArcReduction SegmentExtraction

/-- **An inner port returns at once.** For any tiling T with `Terminates` at the block of `c`, a port of the block
whose half-edge lies on the four-arc loop about the north-east corner of `c` has its first return at index 0, at the
port whose half-edge is the cross partner of its own, which lies on the loop too, and the first-return matching
pairs the two. -/
theorem inner_port_immediate_return (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c)) (p : (blockCells c).Port)
    (hp : FourArcLoop c ((blockCells c).global p)) :
    ∃ p' : (blockCells c).Port, (blockCells c).global p' = cross ((blockCells c).global p) ∧
      FourArcLoop c ((blockCells c).global p') ∧ SegmentExtraction.FirstReturn T (blockCells c) p p' 0 ∧
      (SegmentExtraction.matching T (blockCells c) hT).mate p = p' := by
  have hnb : ∀ i : Fin 8, p ≠ boundaryPort c i := (not_boundaryPort_iff_fourArcLoop c p).mpr hp
  have hin : (blockCells c).Contains (cross ((blockCells c).global p)).cell := by
    apply Classical.byContradiction
    intro hout
    obtain ⟨i, hi⟩ := (boundaryPort_iff_cross_outside c p).mp hout
    exact hnb i hi
  obtain ⟨p', hg⟩ : ∃ p' : (blockCells c).Port, (blockCells c).global p' = cross ((blockCells c).global p) :=
    ⟨⟨⟨_, hin⟩, _⟩, rfl⟩
  have hp' : FourArcLoop c ((blockCells c).global p') := by
    apply (not_boundaryPort_iff_fourArcLoop c p').mp
    intro i hi
    apply (boundaryPort_iff_cross_outside c p').mpr ⟨i, hi⟩
    rw [hg, cross_involutive]
    exact p.cell.property
  exact ⟨p', hg, hp', empty_segment T (blockCells c) p p' hg.symm,
    empty_segment_endpoint T (blockCells c) hT p p' hg.symm⟩

/-- **A boundary return is a positive exterior return.** For any tiling T, a first return from a boundary port of
the block of `c` has a positive index and ends at a boundary port. -/
theorem boundary_first_return_positive (T : Configuration) (c : Cell) (i : Fin 8) (p : (blockCells c).Port) (n : Nat)
    (hret : SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c i) p n) :
    0 < n ∧ ∃ k : Fin 8, p = boundaryPort c k := by
  have hout : ¬ (blockCells c).Contains (cross ((blockCells c).global (boundaryPort c i))).cell :=
    (boundaryPort_iff_cross_outside c _).mpr ⟨i, rfl⟩
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have h1 : (blockCells c).Contains (trajectory T ((blockCells c).global (boundaryPort c i)) 0).cell := by
        rw [hret.1]
        exact p.cell.property
      exact absurd h1 hout
    · exact hpos
  refine ⟨hpos, (boundaryPort_iff_cross_outside c p).mp fun hin => ?_⟩
  exact (firstReturn_symm T (blockCells c) hret).2 0 hpos hin

/-- The first-return mate of a boundary port is a boundary port. -/
private theorem boundary_mate_exists (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c)) (i : Fin 8) :
    ∃ k : Fin 8, (SegmentExtraction.matching T (blockCells c) hT).mate (boundaryPort c i) = boundaryPort c k := by
  obtain ⟨n, hn⟩ := endpoint_segment T (blockCells c) hT (boundaryPort c i)
  obtain ⟨-, k, hk⟩ := boundary_first_return_positive T c i _ n hn
  exact ⟨k, hk⟩

/-- The chosen index is the first-return mate. -/
private theorem boundary_mate_spec (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c)) (i : Fin 8) :
    (SegmentExtraction.matching T (blockCells c) hT).mate (boundaryPort c i) =
      boundaryPort c (Classical.choose (boundary_mate_exists T c hT i)) :=
  Classical.choose_spec (boundary_mate_exists T c hT i)

/-- The chosen index map is an involution. -/
private theorem boundary_mate_involutive (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c)) (i : Fin 8) :
    Classical.choose (boundary_mate_exists T c hT (Classical.choose (boundary_mate_exists T c hT i))) = i := by
  apply boundaryPort_injective c
  rw [← boundary_mate_spec T c hT, ← boundary_mate_spec T c hT]
  exact (SegmentExtraction.matching T (blockCells c) hT).involutive _

/-- The chosen index map has no fixed point. -/
private theorem boundary_mate_ne (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c)) (i : Fin 8) :
    Classical.choose (boundary_mate_exists T c hT i) ≠ i := by
  intro h
  apply (SegmentExtraction.matching T (blockCells c) hT).fixedPointFree (boundaryPort c i)
  rw [boundary_mate_spec T c hT i, h]

/-- The exterior matching E(T, c) of the block of `c` in the tiling T: the mate of the index i is the index k such
that the first-return matching of the block sends the boundary port i to the boundary port k. The existence of k is
proved from the first-return construction; k is unique because the eight ports are distinct. -/
noncomputable def exteriorMatching (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c)) : PerfectMatching (Fin 8) where
  mate i := Classical.choose (boundary_mate_exists T c hT i)
  involutive i := boundary_mate_involutive T c hT i
  fixedPointFree i := boundary_mate_ne T c hT i

/-- **The exterior matching is the first-return matching on the boundary ports.** The first-return matching of the
block of `c` in T sends the boundary port i to the boundary port whose index is the mate of i in
`exteriorMatching T c hT`. -/
theorem exteriorMatching_spec (T : Configuration) (c : Cell) (hT : SegmentExtraction.Terminates T (blockCells c))
    (i : Fin 8) :
    (SegmentExtraction.matching T (blockCells c) hT).mate (boundaryPort c i) =
      boundaryPort c ((exteriorMatching T c hT).mate i) :=
  boundary_mate_spec T c hT i

/-- **Mates and segments.** The mate of i in the exterior matching is k exactly when there is a segment from the
boundary port i to the boundary port k: an actual first return that starts at the cross partner of the port i and
re-enters the block for the first time at the port k. -/
theorem exteriorMatching_mate_iff_segment (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c)) (i k : Fin 8) :
    (exteriorMatching T c hT).mate i = k ↔
      SegmentExtraction.Segment T (blockCells c) (boundaryPort c i) (boundaryPort c k) := by
  rw [segment_endpoint_iff T (blockCells c) hT]
  constructor
  · intro h
    show (SegmentExtraction.matching T (blockCells c) hT).mate (boundaryPort c i) = boundaryPort c k
    rw [exteriorMatching_spec, h]
  · intro h
    apply boundaryPort_injective c
    rw [← exteriorMatching_spec]
    exact h

/-- **Mates and surviving connection.** For distinct indices i and k, the mate of i in the exterior matching is k
exactly when the half-edges `boundaryHalfEdge c i` and `boundaryHalfEdge c k` are connected by cross steps and by
tile-mate steps of T at cells outside the block (the inner tile arcs of the block deleted). -/
theorem exteriorMatching_mate_iff_survivingConnected (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c)) (i k : Fin 8) (hik : i ≠ k) :
    (exteriorMatching T c hT).mate i = k ↔
      SegmentExtraction.SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) (boundaryHalfEdge c k) := by
  show _ ↔ SegmentExtraction.SurvivingConnected T (blockCells c) ((blockCells c).global (boundaryPort c i))
    ((blockCells c).global (boundaryPort c k))
  rw [surviving_ports_iff T (blockCells c) hT, exteriorMatching_spec]
  constructor
  · intro h
    exact Or.inr (by rw [h])
  · rintro (h | h)
    · exact absurd (boundaryPort_injective c i k h) hik
    · exact boundaryPort_injective c _ _ h

/-- **Traces of distinct pairs are disjoint.** For any tiling T, let one first return run from the boundary port i
to the boundary port i′ and another from the boundary port k to the boundary port k′, with k different from i and
from i′. Then no half-edge lies on both traces (each trace: its two end half-edges and both half-edges of every
surviving tile arc it passes). A cell may still be met by both. -/
theorem boundary_traces_disjoint (T : Configuration) (c : Cell) (i i' k k' : Fin 8) (n m : Nat)
    (h₁ : SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c i) (boundaryPort c i') n)
    (h₂ : SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c k) (boundaryPort c k') m) (hki : k ≠ i)
    (hki' : k ≠ i') (r : LatticeHalfEdge) :
    ¬ (SegmentExtraction.OnTrace T (blockCells c) (boundaryPort c i) (boundaryPort c i') n r ∧
      SegmentExtraction.OnTrace T (blockCells c) (boundaryPort c k) (boundaryPort c k') m r) := by
  rintro ⟨r₁, r₂⟩
  have s₁ := (firstReturn_trace_iff T (blockCells c) h₁ r).mpr r₁
  have s₂ := (firstReturn_trace_iff T (blockCells c) h₂ r).mpr r₂
  rcases (firstReturn_two_ports T (blockCells c) h₁ (boundaryPort c k)).mp
      (surviving_trans T (blockCells c) s₁ (surviving_symm T (blockCells c) s₂)) with h | h
  · exact hki (boundaryPort_injective c k i h)
  · exact hki' (boundaryPort_injective c k i' h)

/-- **A trace is closed under cross.** For any tiling T and a first return from the boundary port i to the boundary
port i′, a half-edge lies on its trace exactly when its cross partner does; the two end half-edges included. -/
theorem boundary_trace_cross_iff (T : Configuration) (c : Cell) (i i' : Fin 8) (n : Nat)
    (hret : SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c i) (boundaryPort c i') n)
    (r : LatticeHalfEdge) :
    SegmentExtraction.OnTrace T (blockCells c) (boundaryPort c i) (boundaryPort c i') n (cross r) ↔
      SegmentExtraction.OnTrace T (blockCells c) (boundaryPort c i) (boundaryPort c i') n r := by
  constructor
  · intro h
    have h' := onTrace_cross T (blockCells c) hret h
    rw [cross_involutive] at h'
    exact h'
  · exact onTrace_cross T (blockCells c) hret

#print axioms inner_port_immediate_return
#print axioms boundary_first_return_positive
#print axioms exteriorMatching_spec
#print axioms exteriorMatching_mate_iff_segment
#print axioms exteriorMatching_mate_iff_survivingConnected
#print axioms boundary_traces_disjoint
#print axioms boundary_trace_cross_iff

end TurmiteLean.Highways.PlateauExteriorMatching
