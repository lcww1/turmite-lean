import TurmiteLean.Highways.PlateauExteriorPathVisits.VisitCount
import TurmiteLean.Highways.PlateauExteriorMatching.GapThreeLaps

/-!
# Exact visit counts of the exterior first-return paths at gap three: the four paths at the laps ℓ = j − 1 and j (new module)

New in the M2 milestone of 2026-12-17 on the exact visit counts of the exterior first-return paths at gap three. It
proves the Lean target written out in §6.8 of the report `docs/m2_exterior_matching_report.md` (lines 848 to 871), for
the actual blank walk, with the corresponding statements at the lap ℓ; steps 5a and 5b of §6.6 behind it were paper
reasoning until these modules. It imports the sibling module `VisitCount` and the accepted module
`TurmiteLean.Highways.PlateauExteriorMatching.GapThreeLaps`. It changes no existing module.

**Setting.** As in `PlateauExteriorMatching.GapThreeLaps`: σ_m is `lapIter m Parity.blank`, T_m its tiling and Γ_m its
origin curve; H is u % 2 = 1, v % 2 = 1, u < v, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ` and v = u + ρ + 3 for
arbitrary u, v and ρ (every admissible ρ, both slide outcomes); δ q = 1 is `labelDifference u v q = 1`; O(q) is the
all-odd premise; K is the curve of q in T_u, kept at u; j is `carryingLap u ρ q` and ℓ = j − 1, so (ℓ, j) is
(u + ρ, u + ρ + 1) when the history label b of q at u is 1 and (u + ρ + 1, u + ρ + 2) when b = 0
(`carryingLap_pred_of_gap_three`). Both values of b are covered. The block is that of a cell c with K = `FourArcLoop c`.

**Conventions.** One direction per unordered pair, with the existing Fin 8 indices (one less than the audit's
subscripts): at j the paths of Q run 1 → 2, 3 → 4, 5 → 6 and 7 → 0 (the wraparound pair), starts 1, 3, 5, 7; at ℓ the
paths of P run 0 → 1, 2 → 3, 4 → 5 and 6 → 7, starts 0, 2, 4, 6. States, the uncounted returning index and one arc per
index are as in `NoRepetition`. Each tiling is the actual tiling of its lap, used on its own: nothing says that T_ℓ
and T_j agree outside the block.

**What is proved.** Under H, δ q = 1, O(q), K = `FourArcLoop c` and four first returns at j from the starts 1, 3, 5,
7: a half-edge outside the block lies on Γ_j exactly when it is a state or the tile mate of a state of one of the four
paths (`new_exterior_paths_cover_origin_curve_of_gap_three`, D1), and every cell x outside the block has
`visitCount σ_j x` equal to the sum of the four filter lengths (`new_exterior_paths_count_visits_of_gap_three`, D2, the
target of §6.8 with its name, orientation, natural-number counts, quantifiers and endpoint conventions). The same at ℓ
with the starts 0, 2, 4, 6 (D3, D4). For a given c the four lengths exist, are positive, are chosen before x and give
the count at every x outside the block, at j (E1) and at ℓ (E2); from H, δ q = 1 and O(q) alone there is one c with
K = `FourArcLoop c`, the incident cells exactly its block, and both counts (E3).

**How.** The eight boundary half-edges lie on Γ_ℓ and Γ_j (`four_arc_block_boundary_on_origin_curve_of_gap_three`).
The four given returns form a family over the path indices (`returns_of_four`, the lengths as a table over the four
indices); starts and ends are finite tables whose cover and distinctness `decide` checks. B1 with `exists_fin4_iff`
gives D1 and D3 (`onGamma_iff_of_four_returns`), C3 gives D2 and D4 (`visitCount_of_four_returns`). E1 and E2: the
segment characterisations of `four_arc_block_exterior_segments_of_gap_three` with `pairP_pairQ_table` give the lengths
and their first returns before x is quantified, `boundary_first_return_positive` their positivity, D2 or D4 the count.
E3 takes the one c of `all_odd_support_curve_exterior_matchings_of_gap_three`. Other lengths with returns from the same
starts equal these (B4). No relation between the lengths at the two laps is stated.

**Inherited, not reproved.** The theorems of `GapThreeLaps` named above, `boundary_first_return_positive`
(`ExteriorMatching`) and `pairP_pairQ_table` (`BlockPorts`); `lapIter`, `Parity.blank`, `tiling`, `parity`, `OnGamma`,
`labelDifference`, `BlankReturnDataEq`, `FirstSinglePass`, `CurveIncident`, `carryingLap`, `visitCount`, `axisEdge`.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists; it does not say that every support curve has an even cell, answers nothing
about P3, does not say that the cells of the four paths are disjoint or that every half-edge is a state, and leaves
the projected exchange graph and the site bounds to paper. No lap, field, visit count, label, tiling or curve is
evaluated at a concrete index. Question (E) of the audit stays open.
-/

namespace TurmiteLean.Highways.PlateauExteriorPathVisits
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSupportCurveRows PlateauFourArcReduction
open PlateauExteriorMatching

/-- An existence over the four path indices is a disjunction of four cases. -/
private theorem exists_fin4_iff (P : Fin 4 → Prop) : (∃ a : Fin 4, P a) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨⟨_ | _ | _ | _ | m, hm⟩, ha⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr ha))
    · exact absurd hm (by omega)
  · rintro (ha | ha | ha | ha)
    · exact ⟨0, ha⟩
    · exact ⟨1, ha⟩
    · exact ⟨2, ha⟩
    · exact ⟨3, ha⟩

/-- Four first returns given one by one form a family over the path indices, its lengths a table of m₀ to m₃. -/
private theorem returns_of_four (T : Configuration) (c : Cell) (s t : Fin 4 → Fin 8) (m₀ m₁ m₂ m₃ : Nat)
    (h₀ : SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c (s 0)) (boundaryPort c (t 0)) m₀)
    (h₁ : SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c (s 1)) (boundaryPort c (t 1)) m₁)
    (h₂ : SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c (s 2)) (boundaryPort c (t 2)) m₂)
    (h₃ : SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c (s 3)) (boundaryPort c (t 3)) m₃) :
    ∀ a : Fin 4, SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c (s a)) (boundaryPort c (t a))
      (if a.val = 0 then m₀ else if a.val = 1 then m₁ else if a.val = 2 then m₂ else m₃) := by
  intro a
  rcases a with ⟨_ | _ | _ | _ | k, hk⟩
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact absurd hk (by omega)

/-- The curve outside the block for four first returns given one by one (B1 with the four cases written out). -/
private theorem onGamma_iff_of_four_returns (σ : SymbolField) (c : Cell) (s t : Fin 4 → Fin 8) (m₀ m₁ m₂ m₃ : Nat)
    (h₀ : SegmentExtraction.FirstReturn (tiling σ) (blockCells c) (boundaryPort c (s 0)) (boundaryPort c (t 0)) m₀)
    (h₁ : SegmentExtraction.FirstReturn (tiling σ) (blockCells c) (boundaryPort c (s 1)) (boundaryPort c (t 1)) m₁)
    (h₂ : SegmentExtraction.FirstReturn (tiling σ) (blockCells c) (boundaryPort c (s 2)) (boundaryPort c (t 2)) m₂)
    (h₃ : SegmentExtraction.FirstReturn (tiling σ) (blockCells c) (boundaryPort c (s 3)) (boundaryPort c (t 3)) m₃)
    (hcover : ∀ i : Fin 8, ∃ a : Fin 4, i = s a ∨ i = t a) (hΓ : ∀ i : Fin 8, OnGamma σ (boundaryHalfEdge c i))
    (z : LatticeHalfEdge) (hz : ¬ FourArcBlock c z.cell) :
    OnGamma σ z ↔
      (∃ k, k < m₀ ∧ (z = SegmentExtraction.trajectory (tiling σ) ((blockCells c).global (boundaryPort c (s 0))) k ∨
        z = (tiling σ).internal (SegmentExtraction.trajectory (tiling σ) ((blockCells c).global (boundaryPort c (s 0)))
          k))) ∨
      (∃ k, k < m₁ ∧ (z = SegmentExtraction.trajectory (tiling σ) ((blockCells c).global (boundaryPort c (s 1))) k ∨
        z = (tiling σ).internal (SegmentExtraction.trajectory (tiling σ) ((blockCells c).global (boundaryPort c (s 1)))
          k))) ∨
      (∃ k, k < m₂ ∧ (z = SegmentExtraction.trajectory (tiling σ) ((blockCells c).global (boundaryPort c (s 2))) k ∨
        z = (tiling σ).internal (SegmentExtraction.trajectory (tiling σ) ((blockCells c).global (boundaryPort c (s 2)))
          k))) ∨
      (∃ k, k < m₃ ∧ (z = SegmentExtraction.trajectory (tiling σ) ((blockCells c).global (boundaryPort c (s 3))) k ∨
        z = (tiling σ).internal (SegmentExtraction.trajectory (tiling σ) ((blockCells c).global (boundaryPort c (s 3)))
          k))) :=
  (boundary_curve_iff_on_four_paths (tiling σ) c s t
    (fun a => if a.val = 0 then m₀ else if a.val = 1 then m₁ else if a.val = 2 then m₂ else m₃)
    (returns_of_four (tiling σ) c s t m₀ m₁ m₂ m₃ h₀ h₁ h₂ h₃) hcover axisEdge hΓ z hz).trans (exists_fin4_iff _)

/-- The exact count for four first returns given one by one (C3 with the four lengths written out). -/
private theorem visitCount_of_four_returns (σ : SymbolField) (c : Cell) (s t : Fin 4 → Fin 8) (m₀ m₁ m₂ m₃ : Nat)
    (h₀ : SegmentExtraction.FirstReturn (tiling σ) (blockCells c) (boundaryPort c (s 0)) (boundaryPort c (t 0)) m₀)
    (h₁ : SegmentExtraction.FirstReturn (tiling σ) (blockCells c) (boundaryPort c (s 1)) (boundaryPort c (t 1)) m₁)
    (h₂ : SegmentExtraction.FirstReturn (tiling σ) (blockCells c) (boundaryPort c (s 2)) (boundaryPort c (t 2)) m₂)
    (h₃ : SegmentExtraction.FirstReturn (tiling σ) (blockCells c) (boundaryPort c (s 3)) (boundaryPort c (t 3)) m₃)
    (hcover : ∀ i : Fin 8, ∃ a : Fin 4, i = s a ∨ i = t a) (hdist : ∀ a b : Fin 4, a ≠ b → s b ≠ s a ∧ s b ≠ t a)
    (hΓ : ∀ i : Fin 8, OnGamma σ (boundaryHalfEdge c i)) (x : Cell) (hx : ¬ FourArcBlock c x) :
    visitCount σ x =
      ((List.range m₀).filter fun k => decide ((SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 0))) k).cell = x)).length +
      ((List.range m₁).filter fun k => decide ((SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 1))) k).cell = x)).length +
      ((List.range m₂).filter fun k => decide ((SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 2))) k).cell = x)).length +
      ((List.range m₃).filter fun k => decide ((SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 3))) k).cell = x)).length :=
  exterior_path_visits_eq_visitCount σ c s t
    (fun a => if a.val = 0 then m₀ else if a.val = 1 then m₁ else if a.val = 2 then m₂ else m₃)
    (returns_of_four (tiling σ) c s t m₀ m₁ m₂ m₃ h₀ h₁ h₂ h₃) hcover hdist hΓ x hx

/-- **The new paths cover Γ_j outside the block.** Under H, δ q = 1, O(q) and K = `FourArcLoop c`, for first returns
at the carrying lap j from the boundary ports 1, 3, 5, 7 to 2, 4, 6, 0 of the block of c with lengths n₁, n₃, n₅, n₇:
a half-edge z with its cell outside the block lies on the origin curve of j exactly when it is the state at some index
below its path length of one of the four paths, or the tile mate of such a state. -/
theorem new_exterior_paths_cover_origin_curve_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z)
    (n₁ n₃ n₅ n₇ : Nat)
    (h₁ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
      (boundaryPort c 1) (boundaryPort c 2) n₁)
    (h₃ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
      (boundaryPort c 3) (boundaryPort c 4) n₃)
    (h₅ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
      (boundaryPort c 5) (boundaryPort c 6) n₅)
    (h₇ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
      (boundaryPort c 7) (boundaryPort c 0) n₇)
    (z : LatticeHalfEdge) (hz : ¬ FourArcBlock c z.cell) :
    OnGamma (lapIter (carryingLap u ρ q) Parity.blank) z ↔
      (∃ k, k < n₁ ∧ (z = SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q) Parity.blank))
        ((blockCells c).global (boundaryPort c 1)) k ∨ z = (tiling (lapIter (carryingLap u ρ q) Parity.blank)).internal
        (SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q) Parity.blank))
          ((blockCells c).global (boundaryPort c 1)) k))) ∨
      (∃ k, k < n₃ ∧ (z = SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q) Parity.blank))
        ((blockCells c).global (boundaryPort c 3)) k ∨ z = (tiling (lapIter (carryingLap u ρ q) Parity.blank)).internal
        (SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q) Parity.blank))
          ((blockCells c).global (boundaryPort c 3)) k))) ∨
      (∃ k, k < n₅ ∧ (z = SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q) Parity.blank))
        ((blockCells c).global (boundaryPort c 5)) k ∨ z = (tiling (lapIter (carryingLap u ρ q) Parity.blank)).internal
        (SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q) Parity.blank))
          ((blockCells c).global (boundaryPort c 5)) k))) ∨
      (∃ k, k < n₇ ∧ (z = SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q) Parity.blank))
        ((blockCells c).global (boundaryPort c 7)) k ∨ z = (tiling (lapIter (carryingLap u ρ q) Parity.blank)).internal
        (SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q) Parity.blank))
          ((blockCells c).global (boundaryPort c 7)) k))) :=
  onGamma_iff_of_four_returns (lapIter (carryingLap u ρ q) Parity.blank) c
    (fun a => if a.val = 0 then 1 else if a.val = 1 then 3 else if a.val = 2 then 5 else 7)
    (fun a => if a.val = 0 then 2 else if a.val = 1 then 4 else if a.val = 2 then 6 else 0)
    n₁ n₃ n₅ n₇ h₁ h₃ h₅ h₇ (by decide)
    (fun i => (four_arc_block_boundary_on_origin_curve_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK i).2)
    z hz

/-- **The new paths count the visits at j (the target of §6.8).** Under H, δ q = 1, O(q) and K = `FourArcLoop c`, for
first returns at the carrying lap j from the boundary ports 1, 3, 5, 7 to 2, 4, 6, 0 of the block of c with lengths
n₁, n₃, n₅, n₇: every cell x outside the block has visit count at j equal to the sum over the four paths of the number
of indices below the path length at which the state lies at x. -/
theorem new_exterior_paths_count_visits_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z)
    (n₁ n₃ n₅ n₇ : Nat)
    (h₁ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
      (boundaryPort c 1) (boundaryPort c 2) n₁)
    (h₃ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
      (boundaryPort c 3) (boundaryPort c 4) n₃)
    (h₅ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
      (boundaryPort c 5) (boundaryPort c 6) n₅)
    (h₇ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
      (boundaryPort c 7) (boundaryPort c 0) n₇)
    (x : Cell) (hx : ¬ FourArcBlock c x) :
    visitCount (lapIter (carryingLap u ρ q) Parity.blank) x =
      ((List.range n₁).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 1)) k).cell = x)).length +
      ((List.range n₃).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 3)) k).cell = x)).length +
      ((List.range n₅).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 5)) k).cell = x)).length +
      ((List.range n₇).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 7)) k).cell = x)).length :=
  visitCount_of_four_returns (lapIter (carryingLap u ρ q) Parity.blank) c
    (fun a => if a.val = 0 then 1 else if a.val = 1 then 3 else if a.val = 2 then 5 else 7)
    (fun a => if a.val = 0 then 2 else if a.val = 1 then 4 else if a.val = 2 then 6 else 0)
    n₁ n₃ n₅ n₇ h₁ h₃ h₅ h₇ (by decide) (by decide)
    (fun i => (four_arc_block_boundary_on_origin_curve_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK i).2)
    x hx

/-- **The old paths cover Γ_ℓ outside the block.** Under H, δ q = 1, O(q) and K = `FourArcLoop c`, for first returns
at the lap ℓ = j − 1 from the boundary ports 0, 2, 4, 6 to 1, 3, 5, 7 of the block of c with lengths n₀, n₂, n₄, n₆: a
half-edge z with its cell outside the block lies on the origin curve of ℓ exactly when it is the state at some index
below its path length of one of the four paths, or the tile mate of such a state. -/
theorem old_exterior_paths_cover_origin_curve_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z)
    (n₀ n₂ n₄ n₆ : Nat)
    (h₀ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
      (boundaryPort c 0) (boundaryPort c 1) n₀)
    (h₂ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
      (boundaryPort c 2) (boundaryPort c 3) n₂)
    (h₄ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
      (boundaryPort c 4) (boundaryPort c 5) n₄)
    (h₆ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
      (boundaryPort c 6) (boundaryPort c 7) n₆)
    (z : LatticeHalfEdge) (hz : ¬ FourArcBlock c z.cell) :
    OnGamma (lapIter (carryingLap u ρ q - 1) Parity.blank) z ↔
      (∃ k, k < n₀ ∧ (z = SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank))
        ((blockCells c).global (boundaryPort c 0)) k ∨
        z = (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)).internal
        (SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank))
          ((blockCells c).global (boundaryPort c 0)) k))) ∨
      (∃ k, k < n₂ ∧ (z = SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank))
        ((blockCells c).global (boundaryPort c 2)) k ∨
        z = (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)).internal
        (SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank))
          ((blockCells c).global (boundaryPort c 2)) k))) ∨
      (∃ k, k < n₄ ∧ (z = SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank))
        ((blockCells c).global (boundaryPort c 4)) k ∨
        z = (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)).internal
        (SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank))
          ((blockCells c).global (boundaryPort c 4)) k))) ∨
      (∃ k, k < n₆ ∧ (z = SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank))
        ((blockCells c).global (boundaryPort c 6)) k ∨
        z = (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)).internal
        (SegmentExtraction.trajectory (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank))
          ((blockCells c).global (boundaryPort c 6)) k))) :=
  onGamma_iff_of_four_returns (lapIter (carryingLap u ρ q - 1) Parity.blank) c
    (fun a => if a.val = 0 then 0 else if a.val = 1 then 2 else if a.val = 2 then 4 else 6)
    (fun a => if a.val = 0 then 1 else if a.val = 1 then 3 else if a.val = 2 then 5 else 7)
    n₀ n₂ n₄ n₆ h₀ h₂ h₄ h₆ (by decide)
    (fun i => (four_arc_block_boundary_on_origin_curve_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK i).1)
    z hz

/-- **The old paths count the visits at ℓ.** Under H, δ q = 1, O(q) and K = `FourArcLoop c`, for first returns at the
lap ℓ = j − 1 from the boundary ports 0, 2, 4, 6 to 1, 3, 5, 7 of the block of c with lengths n₀, n₂, n₄, n₆: every
cell x outside the block has visit count at ℓ equal to the sum over the four paths of the number of indices below the
path length at which the state lies at x. -/
theorem old_exterior_paths_count_visits_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z)
    (n₀ n₂ n₄ n₆ : Nat)
    (h₀ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
      (boundaryPort c 0) (boundaryPort c 1) n₀)
    (h₂ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
      (boundaryPort c 2) (boundaryPort c 3) n₂)
    (h₄ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
      (boundaryPort c 4) (boundaryPort c 5) n₄)
    (h₆ : SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
      (boundaryPort c 6) (boundaryPort c 7) n₆)
    (x : Cell) (hx : ¬ FourArcBlock c x) :
    visitCount (lapIter (carryingLap u ρ q - 1) Parity.blank) x =
      ((List.range n₀).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 0)) k).cell =
            x)).length +
      ((List.range n₂).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 2)) k).cell =
            x)).length +
      ((List.range n₄).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 4)) k).cell =
            x)).length +
      ((List.range n₆).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 6)) k).cell =
            x)).length :=
  visitCount_of_four_returns (lapIter (carryingLap u ρ q - 1) Parity.blank) c
    (fun a => if a.val = 0 then 0 else if a.val = 1 then 2 else if a.val = 2 then 4 else 6)
    (fun a => if a.val = 0 then 1 else if a.val = 1 then 3 else if a.val = 2 then 5 else 7)
    n₀ n₂ n₄ n₆ h₀ h₂ h₄ h₆ (by decide) (by decide)
    (fun i => (four_arc_block_boundary_on_origin_curve_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK i).1)
    x hx

/-- **The new path lengths exist.** Under H, δ q = 1, O(q) and K = `FourArcLoop c`: there are positive lengths n₁, n₃,
n₅, n₇ of first returns at the carrying lap j from the boundary ports 1, 3, 5, 7 to 2, 4, 6, 0 of the block of c, chosen
before any cell, such that every cell outside the block has its visit count at j given by the sum of the four filter
lengths. -/
theorem new_exterior_path_counts_exist_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) :
    ∃ n₁ n₃ n₅ n₇ : Nat, (0 < n₁ ∧ 0 < n₃ ∧ 0 < n₅ ∧ 0 < n₇) ∧
      (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
        (boundaryPort c 1) (boundaryPort c 2) n₁) ∧
      (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
        (boundaryPort c 3) (boundaryPort c 4) n₃) ∧
      (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
        (boundaryPort c 5) (boundaryPort c 6) n₅) ∧
      (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
        (boundaryPort c 7) (boundaryPort c 0) n₇) ∧
      ∀ x : Cell, ¬ FourArcBlock c x → visitCount (lapIter (carryingLap u ρ q) Parity.blank) x =
        ((List.range n₁).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 1)) k).cell =
            x)).length +
        ((List.range n₃).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 3)) k).cell =
            x)).length +
        ((List.range n₅).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 5)) k).cell =
            x)).length +
        ((List.range n₇).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 7)) k).cell =
            x)).length := by
  have hseg := (four_arc_block_exterior_segments_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK).2
  obtain ⟨-, ⟨-, q₁, -, q₃, -, q₅, -, q₇⟩⟩ := pairP_pairQ_table
  obtain ⟨n₁, h₁⟩ := (hseg 1 2).mpr q₁.symm
  obtain ⟨n₃, h₃⟩ := (hseg 3 4).mpr q₃.symm
  obtain ⟨n₅, h₅⟩ := (hseg 5 6).mpr q₅.symm
  obtain ⟨n₇, h₇⟩ := (hseg 7 0).mpr q₇.symm
  exact ⟨n₁, n₃, n₅, n₇, ⟨(boundary_first_return_positive _ c 1 _ n₁ h₁).1,
    (boundary_first_return_positive _ c 3 _ n₃ h₃).1, (boundary_first_return_positive _ c 5 _ n₅ h₅).1,
    (boundary_first_return_positive _ c 7 _ n₇ h₇).1⟩, h₁, h₃, h₅, h₇, fun x hx =>
    new_exterior_paths_count_visits_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK n₁ n₃ n₅ n₇ h₁ h₃ h₅ h₇
      x hx⟩

/-- **The old path lengths exist.** Under H, δ q = 1, O(q) and K = `FourArcLoop c`: there are positive lengths n₀, n₂,
n₄, n₆ of first returns at the lap ℓ = j − 1 from the boundary ports 0, 2, 4, 6 to 1, 3, 5, 7 of the block of c, chosen
before any cell, such that every cell outside the block has its visit count at ℓ given by the sum of the four filter
lengths. -/
theorem old_exterior_path_counts_exist_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) (c : Cell)
    (hK : ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) :
    ∃ n₀ n₂ n₄ n₆ : Nat, (0 < n₀ ∧ 0 < n₂ ∧ 0 < n₄ ∧ 0 < n₆) ∧
      (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
        (boundaryPort c 0) (boundaryPort c 1) n₀) ∧
      (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
        (boundaryPort c 2) (boundaryPort c 3) n₂) ∧
      (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
        (boundaryPort c 4) (boundaryPort c 5) n₄) ∧
      (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
        (boundaryPort c 6) (boundaryPort c 7) n₆) ∧
      ∀ x : Cell, ¬ FourArcBlock c x → visitCount (lapIter (carryingLap u ρ q - 1) Parity.blank) x =
        ((List.range n₀).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 0)) k).cell =
            x)).length +
        ((List.range n₂).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 2)) k).cell =
            x)).length +
        ((List.range n₄).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 4)) k).cell =
            x)).length +
        ((List.range n₆).filter fun k => decide ((SegmentExtraction.trajectory
          (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 6)) k).cell =
            x)).length := by
  have hseg := (four_arc_block_exterior_segments_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK).1
  obtain ⟨⟨p₀, -, p₂, -, p₄, -, p₆, -⟩, -⟩ := pairP_pairQ_table
  obtain ⟨n₀, h₀⟩ := (hseg 0 1).mpr p₀.symm
  obtain ⟨n₂, h₂⟩ := (hseg 2 3).mpr p₂.symm
  obtain ⟨n₄, h₄⟩ := (hseg 4 5).mpr p₄.symm
  obtain ⟨n₆, h₆⟩ := (hseg 6 7).mpr p₆.symm
  exact ⟨n₀, n₂, n₄, n₆, ⟨(boundary_first_return_positive _ c 0 _ n₀ h₀).1,
    (boundary_first_return_positive _ c 2 _ n₂ h₂).1, (boundary_first_return_positive _ c 4 _ n₄ h₄).1,
    (boundary_first_return_positive _ c 6 _ n₆ h₆).1⟩, h₀, h₂, h₄, h₆, fun x hx =>
    old_exterior_paths_count_visits_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK n₀ n₂ n₄ n₆ h₀ h₂ h₄ h₆
      x hx⟩

/-- **The exterior path counts of an all-odd support curve at gap three.** From H, δ q = 1 and O(q) alone: there is one
cell c such that the curve of q at u is exactly the four-arc loop about the north-east corner of c, the cells incident
to that curve are exactly the four cells of its block, and for this c there are positive lengths of the four first
returns at ℓ from the starts 0, 2, 4, 6 and at j from the starts 1, 3, 5, 7, each chosen before any cell, that give the
visit counts at ℓ and at j of every cell outside the block. -/
theorem all_odd_support_curve_exterior_path_counts_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1)
    (hodd : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 1) :
    ∃ c : Cell, (∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ↔ FourArcLoop c z) ∧
      (∀ x : Cell, CurveIncident u q x ↔ FourArcBlock c x) ∧
      (∃ n₀ n₂ n₄ n₆ : Nat, (0 < n₀ ∧ 0 < n₂ ∧ 0 < n₄ ∧ 0 < n₆) ∧
        (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
          (boundaryPort c 0) (boundaryPort c 1) n₀) ∧
        (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
          (boundaryPort c 2) (boundaryPort c 3) n₂) ∧
        (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
          (boundaryPort c 4) (boundaryPort c 5) n₄) ∧
        (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) (blockCells c)
          (boundaryPort c 6) (boundaryPort c 7) n₆) ∧
        ∀ x : Cell, ¬ FourArcBlock c x → visitCount (lapIter (carryingLap u ρ q - 1) Parity.blank) x =
          ((List.range n₀).filter fun k => decide ((SegmentExtraction.trajectory
            (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 0)) k).cell =
              x)).length +
          ((List.range n₂).filter fun k => decide ((SegmentExtraction.trajectory
            (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 2)) k).cell =
              x)).length +
          ((List.range n₄).filter fun k => decide ((SegmentExtraction.trajectory
            (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 4)) k).cell =
              x)).length +
          ((List.range n₆).filter fun k => decide ((SegmentExtraction.trajectory
            (tiling (lapIter (carryingLap u ρ q - 1) Parity.blank)) ((blockCells c).global (boundaryPort c 6)) k).cell =
              x)).length) ∧
      (∃ n₁ n₃ n₅ n₇ : Nat, (0 < n₁ ∧ 0 < n₃ ∧ 0 < n₅ ∧ 0 < n₇) ∧
        (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
          (boundaryPort c 1) (boundaryPort c 2) n₁) ∧
        (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
          (boundaryPort c 3) (boundaryPort c 4) n₃) ∧
        (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
          (boundaryPort c 5) (boundaryPort c 6) n₅) ∧
        (SegmentExtraction.FirstReturn (tiling (lapIter (carryingLap u ρ q) Parity.blank)) (blockCells c)
          (boundaryPort c 7) (boundaryPort c 0) n₇) ∧
        ∀ x : Cell, ¬ FourArcBlock c x → visitCount (lapIter (carryingLap u ρ q) Parity.blank) x =
          ((List.range n₁).filter fun k => decide ((SegmentExtraction.trajectory
            (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 1)) k).cell =
              x)).length +
          ((List.range n₃).filter fun k => decide ((SegmentExtraction.trajectory
            (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 3)) k).cell =
              x)).length +
          ((List.range n₅).filter fun k => decide ((SegmentExtraction.trajectory
            (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 5)) k).cell =
              x)).length +
          ((List.range n₇).filter fun k => decide ((SegmentExtraction.trajectory
            (tiling (lapIter (carryingLap u ρ q) Parity.blank)) ((blockCells c).global (boundaryPort c 7)) k).cell =
              x)).length) := by
  obtain ⟨c, hK, hI, -, -⟩ := all_odd_support_curve_exterior_matchings_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd
  exact ⟨c, hK, hI, old_exterior_path_counts_exist_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK,
    new_exterior_path_counts_exist_of_gap_three u v ρ hu hv huv h hρ hgap q hq hodd c hK⟩

#print axioms new_exterior_paths_cover_origin_curve_of_gap_three
#print axioms new_exterior_paths_count_visits_of_gap_three
#print axioms old_exterior_paths_cover_origin_curve_of_gap_three
#print axioms old_exterior_paths_count_visits_of_gap_three
#print axioms new_exterior_path_counts_exist_of_gap_three
#print axioms old_exterior_path_counts_exist_of_gap_three
#print axioms all_odd_support_curve_exterior_path_counts_of_gap_three

end TurmiteLean.Highways.PlateauExteriorPathVisits
