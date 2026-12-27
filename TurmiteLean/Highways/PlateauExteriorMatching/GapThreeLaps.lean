import TurmiteLean.Parity.CurvePeriod
import TurmiteLean.Highways.PlateauFourArcReduction.GapThree
import TurmiteLean.Highways.PlateauExteriorMatching.MatchingClassification

/-!
# The exterior matchings at gap three: the actual laps ℓ = j - 1 and j, and Proposition B (new module)

New in the M2 milestone of 2026-12-17 on the exterior first-return matchings at gap three. It derives Proposition B,
paragraph [3.8] of the paper audit `docs/m2_all_odd_support_curve_four_arc_audit.md` with its inputs [3.3] and [3.4],
and §6 (i.6) to (i.8) of the report `docs/m2_four_arc_reduction_report.md`, for the actual blank walk, paper reasoning
until this module. It imports the sibling module `MatchingClassification` and the accepted modules
`TurmiteLean.Highways.PlateauFourArcReduction.GapThree` and `TurmiteLean.Parity.CurvePeriod`. It changes no existing
module.

**Setting.** As in `PlateauFourArcReduction.GapThree`: σ_m is `lapIter m Parity.blank` and T_m its tiling; H is
u % 2 = 1, v % 2 = 1, u < v, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ` and v = u + ρ + 3, for arbitrary u, v
and ρ (both labels, every admissible ρ, both slide outcomes); δ q = 1 is `labelDifference u v q = 1`; O(q) is the
all-odd premise; K is the curve of q in T_u; j is `carryingLap u ρ q` and ℓ = j - 1, so (ℓ, j) is (u + ρ, u + ρ + 1)
for the label b = 1 and (u + ρ + 1, u + ρ + 2), with j + 1 = v, for b = 0 (`carryingLap_pred_of_gap_three`). T_j is
the actual tiling at j: it can differ from T_ℓ outside the block, and it is never replaced by T_ℓ with the block
switched.

**What is proved.**
* `blockCells_terminates_at_return` (E1): `Terminates` at every return m, for every block and all sixteen ports.
* `four_arc_block_boundary_on_origin_curve_of_gap_three` (E2): under H, δ q = 1, O(q) and K = `FourArcLoop c`, the
  eight boundary half-edges lie on the origin curves Γ_ℓ and Γ_j.
* `four_arc_block_exterior_matching_mates_of_gap_three` (E3): under the same hypotheses and for every proof of
  `Terminates`, the exterior matching is P at ℓ and Q at j, with the first-return mates of the boundary ports.
* `four_arc_block_exterior_segments_of_gap_three` (E4): at ℓ a segment joins the port i to the port k exactly when
  k = P(i), at j exactly when k = Q(i).
* `all_odd_support_curve_exterior_matchings_of_gap_three` (E5): from H, δ q = 1 and O(q) alone, one cell c with
  K = `FourArcLoop c`, the incident cells exactly `FourArcBlock c`, and both segment characterisations at that c.

**How.** E1: `component_finite_at_return` (with `blank_blockAligned`) makes every component finite, and
`finite_affected_implies_termination` gives `Terminates`. E2: at ℓ the side clause of
`all_odd_four_arc_block_passes_of_gap_three` (a side of a block cell is on Γ_ℓ exactly when it is off the loop) and A9
(no boundary half-edge is on the loop); at j the two visits of that theorem and `visitCount_two_iff`. E3: the block
tiles at ℓ are those at u and at j they are switched (`all_odd_four_arc_block_tiles_of_gap_three`), the tiles at u
are the loop pattern (`tiles_of_four_arc_loop`); E2 joins the eight boundary half-edges through `axisEdge`
(`Configuration.curve_equivalence`); D7 at ℓ and D8 at j, then B3. E4 is E3 with B4 and E1. E5 takes the one c of
`all_odd_support_curve_is_four_arc_loop_of_gap_three` and applies E4 to it, so both directions refer to the same
ordered ports of the same block. No termination, connectivity, noncrossing, matching, disjointness, label choice or
agreement premise enters E5.

**Inherited, not reproved.** The theorems of `PlateauFourArcReduction.GapThree` and `tiles_of_four_arc_loop` named
above; `component_finite_at_return` (`Parity.CurvePeriod`); `OnGamma` and `visitCount_two_iff` (`Parity.Lap`);
`lapIter`, `Parity.blank`, `blank_blockAligned`, `tiling`, `parity`, `labelDifference`, `BlankReturnDataEq`,
`FirstSinglePass`, `CurveIncident` and `carryingLap` (`Parity`, `PlateauSeparation`, `PlateauFirstContact`,
`PlateauSupportCurveRows`); `finite_affected_implies_termination`, `Segment` and `matching` (`SegmentExtraction`);
`Configuration.curve_equivalence` (`TilingConnectivity`); A1, A3, A9, B3, B4, D7 and D8 of the sibling modules.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists; it says nothing about the parities of the cells of a four-arc loop beyond
its hypotheses and nothing about P3, and it does not claim that a lap exchanges exactly the block. No lap, field,
visit count, label, tiling or curve is evaluated at a concrete index. Question (E) of the audit stays open.
-/

namespace TurmiteLean.Highways.PlateauExteriorMatching
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSupportCurveRows PlateauFourArcReduction

/-- **Termination at every return.** At every return index m of the blank start, every trajectory that leaves the
block of `c` through a port re-enters the block: `Terminates` holds for the tiling at m and the block, for all
sixteen ports. -/
theorem blockCells_terminates_at_return (m : Nat) (c : Cell) :
    SegmentExtraction.Terminates (tiling (lapIter m Parity.blank)) (blockCells c) :=
  SegmentExtraction.finite_affected_implies_termination _ _ fun p =>
    component_finite_at_return Parity.blank blank_blockAligned m ((blockCells c).global p)

/-- **The eight boundary half-edges lie on both origin curves.** Under the common hypotheses at gap three, δ q = 1
and the all-odd premise, for every cell `c` such that the curve of `q` at `u` is exactly the four-arc loop about the
north-east corner of `c`: every boundary half-edge of the block of `c` lies on the origin curve of the lap ℓ = j - 1
and on that of the lap j, j the carrying lap of `q`. -/
theorem four_arc_block_boundary_on_origin_curve_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z)
    (i : Fin 8) :
    OnGamma (lapIter (carryingLap u ρ q - 1) Parity.blank) (boundaryHalfEdge c i) ∧
      OnGamma (lapIter (carryingLap u ρ q) Parity.blank) (boundaryHalfEdge c i) := by
  have hx : FourArcBlock c (boundaryHalfEdge c i).cell :=
    (blockCells_contains_iff c _).mp (boundaryHalfEdge_cell_mem c i)
  obtain ⟨-, -, ⟨-, -, hside⟩, ⟨h₂, -⟩⟩ :=
    all_odd_four_arc_block_passes_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK _ hx
  have hnl : ¬ FourArcLoop c (boundaryHalfEdge c i) := fun hl =>
    (not_boundaryPort_iff_fourArcLoop c (boundaryPort c i)).mpr hl i rfl
  exact ⟨(hside (boundaryHalfEdge c i).side).mpr hnl, (visitCount_two_iff _ _).mp h₂ _⟩

/-- **The exterior matchings at the two laps.** Under the common hypotheses at gap three, δ q = 1 and the all-odd
premise, for every cell `c` such that the curve of `q` at `u` is exactly the four-arc loop about the north-east corner
of `c`: at the lap ℓ = j - 1 the exterior matching of the block of `c` is P and the first-return matching sends the
boundary port i to the boundary port P(i); at the carrying lap j it is Q, with the port i sent to the port Q(i). This
holds for every proof of `Terminates` at either lap. -/
theorem four_arc_block_exterior_matching_mates_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) :
    (∀ (hT : SegmentExtraction.Terminates (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c))
        (i : Fin 8),
        (exteriorMatching (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) c hT).mate i = pairP i ∧
          (SegmentExtraction.matching (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c) hT).mate
            (boundaryPort c i) = boundaryPort c (pairP i)) ∧
      (∀ (hT : SegmentExtraction.Terminates (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c))
        (i : Fin 8),
        (exteriorMatching (tiling (lapIter (carryingLap u ρ q) Parity.blank)) c hT).mate i = pairQ i ∧
          (SegmentExtraction.matching (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c) hT).mate
            (boundaryPort c i) = boundaryPort c (pairQ i)) := by
  have hblock := fun (x : Cell) (hx : FourArcBlock c x) =>
    all_odd_four_arc_block_tiles_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK x hx
  obtain ⟨tc, td, te, tn⟩ := tiles_of_four_arc_loop _ q c hK
  have b₀ : FourArcBlock c c := Or.inl rfl
  have b₁ : FourArcBlock c (c.1 + 1, c.2) := Or.inr (Or.inl rfl)
  have b₂ : FourArcBlock c (c.1, c.2 + 1) := Or.inr (Or.inr (Or.inl rfl))
  have b₃ : FourArcBlock c (c.1 + 1, c.2 + 1) := Or.inr (Or.inr (Or.inr rfl))
  have hloop : tiling (lapIter (carryingLap u ρ q - 1) Parity.blank) c = .neSw ∧
      tiling (lapIter (carryingLap u ρ q - 1) Parity.blank) (c.1 + 1, c.2 + 1) = .neSw ∧
      tiling (lapIter (carryingLap u ρ q - 1) Parity.blank) (c.1 + 1, c.2) = .nwSe ∧
      tiling (lapIter (carryingLap u ρ q - 1) Parity.blank) (c.1, c.2 + 1) = .nwSe :=
    ⟨(hblock _ b₀).1.trans tc, (hblock _ b₃).1.trans td, (hblock _ b₁).1.trans te, (hblock _ b₂).1.trans tn⟩
  have hswitched : tiling (lapIter (carryingLap u ρ q) Parity.blank) c = .nwSe ∧
      tiling (lapIter (carryingLap u ρ q) Parity.blank) (c.1 + 1, c.2 + 1) = .nwSe ∧
      tiling (lapIter (carryingLap u ρ q) Parity.blank) (c.1 + 1, c.2) = .neSw ∧
      tiling (lapIter (carryingLap u ρ q) Parity.blank) (c.1, c.2 + 1) = .neSw := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hblock _ b₀).2.1, tc]
      rfl
    · rw [(hblock _ b₃).2.1, td]
      rfl
    · rw [(hblock _ b₁).2.1, te]
      rfl
    · rw [(hblock _ b₂).2.1, tn]
      rfl
  have hon := four_arc_block_boundary_on_origin_curve_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK
  have hconnℓ : ∀ i k : Fin 8, (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)).CurveConnected
      (boundaryHalfEdge c i) (boundaryHalfEdge c k) := fun i k =>
    (Configuration.curve_equivalence _).trans ((Configuration.curve_equivalence _).symm (hon i).1) (hon k).1
  have hconnj : ∀ i k : Fin 8, (tiling (lapIter (carryingLap u ρ q) Parity.blank)).CurveConnected
      (boundaryHalfEdge c i) (boundaryHalfEdge c k) := fun i k =>
    (Configuration.curve_equivalence _).trans ((Configuration.curve_equivalence _).symm (hon i).2) (hon k).2
  constructor
  · intro hT i
    have hm := exteriorMatching_eq_pairP_of_loop_pattern _ c hT hloop hconnℓ i
    refine ⟨hm, ?_⟩
    rw [exteriorMatching_spec, hm]
  · intro hT i
    have hm := exteriorMatching_eq_pairQ_of_switched_pattern _ c hT hswitched hconnj i
    refine ⟨hm, ?_⟩
    rw [exteriorMatching_spec, hm]

/-- **The exterior segments at the two laps.** Under the hypotheses of
`four_arc_block_exterior_matching_mates_of_gap_three`: at the lap ℓ = j - 1 there is a segment from the boundary
port i to the boundary port k of the block of `c` exactly when k = P(i), and at the carrying lap j exactly when
k = Q(i). -/
theorem four_arc_block_exterior_segments_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) :
    (∀ i k : Fin 8, SegmentExtraction.Segment (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
        (boundaryPort c i) (boundaryPort c k) ↔ k = pairP i) ∧
      (∀ i k : Fin 8, SegmentExtraction.Segment (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
        (boundaryPort c i) (boundaryPort c k) ↔ k = pairQ i) := by
  obtain ⟨hℓ, hj⟩ := four_arc_block_exterior_matching_mates_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK
  have hTℓ := blockCells_terminates_at_return (carryingLap u ρ q - 1) c
  have hTj := blockCells_terminates_at_return (carryingLap u ρ q) c
  constructor
  · intro i k
    rw [← exteriorMatching_mate_iff_segment _ c hTℓ i k, (hℓ hTℓ i).1]
    exact ⟨fun e => e.symm, fun e => e.symm⟩
  · intro i k
    rw [← exteriorMatching_mate_iff_segment _ c hTj i k, (hj hTj i).1]
    exact ⟨fun e => e.symm, fun e => e.symm⟩

/-- **Proposition B at gap three: the exterior matchings of an all-odd support curve.** For odd return indices
`u < v` of the blank start with equal return data, least single-pass offset ρ and v = u + ρ + 3, and a half-edge `q`
with label difference 1 whose incident cells all have odd symbol at `u`: there is one cell `c` such that the curve of
`q` in the tiling at `u` is exactly the four-arc loop about the north-east corner of `c`, the cells incident to that
curve are exactly the four cells of its block, the segments of the block at the lap ℓ = j - 1 join the boundary ports
exactly as P, and those at the carrying lap j exactly as Q. -/
theorem all_odd_support_curve_exterior_matchings_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) :
    ∃ c : Cell, (∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) ∧
      (∀ x : Cell, CurveIncident u q x ↔ FourArcBlock c x) ∧
      (∀ i k : Fin 8, SegmentExtraction.Segment (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank))
        (blockCells c) (boundaryPort c i) (boundaryPort c k) ↔ k = pairP i) ∧
      (∀ i k : Fin 8, SegmentExtraction.Segment (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
        (boundaryPort c i) (boundaryPort c k) ↔ k = pairQ i) := by
  obtain ⟨c, hK, hI, -, -⟩ :=
    all_odd_support_curve_is_four_arc_loop_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd
  obtain ⟨hℓ, hj⟩ := four_arc_block_exterior_segments_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK
  exact ⟨c, hK, hI, hℓ, hj⟩

#print axioms blockCells_terminates_at_return
#print axioms four_arc_block_boundary_on_origin_curve_of_gap_three
#print axioms four_arc_block_exterior_matching_mates_of_gap_three
#print axioms four_arc_block_exterior_segments_of_gap_three
#print axioms all_odd_support_curve_exterior_matchings_of_gap_three

end TurmiteLean.Highways.PlateauExteriorMatching
