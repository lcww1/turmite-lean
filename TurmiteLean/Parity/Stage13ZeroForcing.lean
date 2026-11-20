import TurmiteLean.Parity.PairChangeConstraints
import TurmiteLean.Parity.Stage13Lookahead

/-!
# The stage-13 paired-change counterexample to universal zero forcing by these constraint families

The m6-stage13-zero-forcing milestone (`docs/m6_stage13_zero_forcing_instruction_verbatim.md`). σ is
`lapIter 13 blank`, V is `visitedIter 13 blank emptyVisited`, p is the reviewed `stage13Candidate` (used as an opaque
name), δ is `stage13Change` := `pairChange σ p` and σ′ is `stage13Alternative` := `changedField σ δ`; K is the
component of p in `tiling σ` and ςK the component of the raw reflection `reflectHalfEdge p`.

The stage-13 facts enter ONLY through the four reviewed inputs: the occurrence `blankResidualOccurrence_thirteen`
(its first clause, the oddness of 13, for the origin label), its residual clause `stage13_candidate_residual`, and
`stage13_candidate_stageAnchorFree`, `stage13_candidate_not_meetsLine`; together with the general blank-history facts
`lapIter_reflect`, `visitedIter_reflect`, `blank_reflInvariant`, `emptyVisited_reflInvariant`, `stageCertificate`
with `blank_blockAligned`, and `originIter_odd`. Every theorem below applies these and the lemmas of
`PairChangeConstraints.lean`; nothing is computed.

* **Part I, the objects and membership of the family C13**: σ and V are reflection-invariant; K and ςK are distinct;
  δ is 1 at p, nonzero, admissible, reflection-invariant and zero on every component meeting the mirror line.
* **Part II, the supporting geometry and labels**: δ is 1 exactly on K ∪ ςK; K and ςK share no cell; every supporting
  cell is odd; each cell of K (of ςK) carries exactly one arc of K (of ςK), derived from the certificate; no cell is a
  cancelling both-arcs cell; the toggle mask is the set of supporting cells; δ is 1 on exactly one entry side of a
  supporting cell and 0 on both entry sides elsewhere.
* **Part III, the constraint families**: corner cells of V reflect to corner cells and δ vanishes on every side of
  every corner cell; every maximal column and row run has parity 0; the stronger half-column form for every column
  u, and the registered family for even u ≠ 0, kept apart.
* **Part IV, the propositions refuted**: `C13`, `Z13`, `HC13`, `Cor13` (transparent wrappers with the commission's
  meanings), the bundled counterexample and the two negations.
* **Part V, the certified alternative**: σ′ ≠ σ, reflection-invariant, with the rotor field, the tiling and the full
  stored stage record of σ, and a certificate with the same visited-set parameter V and the same origin label
  `originIter 13 0` (which is 1, `originIter_odd`) whose label at every half-edge is the stage-13 certificate's label
  plus δ, flipped at p and at ςp.

Not claimed: that σ′ is reachable, unreachable or another actual return, anything about a later stage or another
trajectory's visited history, or that an M6 query requests this label. This refutes universal zero forcing over the
certified alternatives of the family C13 at the authentic odd base return 13; it says nothing about statements
restricted to differences between two actual returns.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Part I — the objects and membership of the family C13 -/

/-- **δ**: the paired change of the stage-13 candidate component and its raw mirror (the reviewed `pairChange`). -/
noncomputable def stage13Change : Labels := pairChange (lapIter 13 blank) stage13Candidate

/-- σ is reflection-invariant (`lapIter_reflect` at the reflection-invariant blank start). -/
theorem stage13_field_reflInvariant : ReflInvariant (lapIter 13 blank) :=
  lapIter_reflect 13 blank blank_reflInvariant

/-- V is reflection-invariant (`visitedIter_reflect`). -/
theorem stage13_visited_reflInvariant : VisitedReflInvariant (visitedIter 13 blank emptyVisited) :=
  visitedIter_reflect 13 blank emptyVisited blank_reflInvariant emptyVisited_reflInvariant

/-- **K and ςK are distinct** (`not_connected_reflect_of_not_meetsLine` from the reviewed line avoidance). -/
theorem stage13_candidate_not_connected_reflect : ¬ (tiling (lapIter 13 blank)).CurveConnected stage13Candidate (reflectHalfEdge stage13Candidate) :=
  not_connected_reflect_of_not_meetsLine (tiling (lapIter 13 blank)) stage13Candidate stage13_candidate_not_meetsLine

/-- **δ p = 1** (`pairChange_self`). -/
theorem stage13Change_candidate : stage13Change stage13Candidate = 1 := by
  show pairChange (lapIter 13 blank) stage13Candidate stage13Candidate = 1
  exact pairChange_self stage13_candidate_not_connected_reflect

/-- **δ is not the zero change.** -/
theorem stage13Change_ne_zero : stage13Change ≠ (fun _ => 0) :=
  labels_ne_zero_of_eq_one stage13Change stage13Candidate stage13Change_candidate

/-- **δ is admissible** (`pairChange_admissible` from the reviewed `StageAnchorFree` and the two invariances). -/
theorem stage13Change_admissible : AdmissibleChange (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Change := by
  show AdmissibleChange (lapIter 13 blank) (visitedIter 13 blank emptyVisited)
    (pairChange (lapIter 13 blank) stage13Candidate)
  exact pairChange_admissible stage13_field_reflInvariant stage13_visited_reflInvariant
    stage13_candidate_stageAnchorFree

/-- **δ is reflection-invariant** (`pairChange_reflect`). -/
theorem stage13Change_reflect : ∀ q : LatticeHalfEdge, stage13Change (reflectHalfEdge q) = stage13Change q := by
  show ∀ q : LatticeHalfEdge, pairChange (lapIter 13 blank) stage13Candidate (reflectHalfEdge q) =
    pairChange (lapIter 13 blank) stage13Candidate q
  exact pairChange_reflect stage13_field_reflInvariant stage13Candidate

/-- **δ is zero on every component meeting the mirror line** (`pairChange_zero_of_meetsLine`). -/
theorem stage13Change_zero_of_meetsLine : ∀ q : LatticeHalfEdge, MeetsLine (tiling (lapIter 13 blank)) q → stage13Change q = 0 := by
  show ∀ q : LatticeHalfEdge, MeetsLine (tiling (lapIter 13 blank)) q →
    pairChange (lapIter 13 blank) stage13Candidate q = 0
  exact pairChange_zero_of_meetsLine stage13_field_reflInvariant stage13_candidate_not_meetsLine

/-! ## Part II — the supporting geometry and labels -/

/-- **δ is 1 exactly on K ∪ ςK** (`pairChange_eq_one_iff` under the distinctness). -/
theorem stage13Change_eq_one_iff : ∀ q : LatticeHalfEdge, stage13Change q = 1 ↔ ((tiling (lapIter 13 blank)).CurveConnected stage13Candidate q ∨ (tiling (lapIter 13 blank)).CurveConnected (reflectHalfEdge stage13Candidate) q) :=
  pairChange_eq_one_iff (lapIter 13 blank) stage13Candidate stage13_candidate_not_connected_reflect

/-- **K and ςK share no cell** (`no_common_cell_of_aboveLine`, from the reviewed above-line clause). -/
theorem stage13_candidate_mirror_no_common_cell : ∀ (x : Cell) (s t : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨x, s⟩ → ¬ (tiling (lapIter 13 blank)).CurveConnected (reflectHalfEdge stage13Candidate) ⟨x, t⟩ := by
  obtain ⟨_, _, habove, _, _⟩ := stage13_candidate_residual
  exact no_common_cell_of_aboveLine (lapIter 13 blank) stage13Candidate stage13_field_reflInvariant habove

/-- **Every supporting cell is odd** (`pairChange_support_odd`, from the reviewed all-odd clause). -/
theorem stage13Change_support_odd : ∀ (x : Cell) (s : Side), stage13Change ⟨x, s⟩ = 1 → parity (lapIter 13 blank x) = 1 := by
  obtain ⟨_, _, _, hodd, _⟩ := stage13_candidate_residual
  exact pairChange_support_odd (lapIter 13 blank) stage13Candidate stage13_field_reflInvariant hodd

/-- **Each cell of K carries exactly one arc of K**, derived from the stage-13 certificate
(`oneArcOn_of_connected_of_odd`). -/
theorem stage13_candidate_oneArc : ∀ (x : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨x, s⟩ → OneArcOn (lapIter 13 blank) stage13Candidate x := by
  obtain ⟨_, _, _, hodd, _⟩ := stage13_candidate_residual
  exact oneArcOn_of_connected_of_odd (lapIter 13 blank) (visitedIter 13 blank emptyVisited) (originIter 13 0)
    stage13Candidate (stageCertificate blank blank_blockAligned 13) hodd

/-- **Each cell of ςK carries exactly one arc of ςK** (`oneArcOn_of_connected_of_odd` with the oddness of ςK,
`odd_of_connected_reflect`). -/
theorem stage13_candidate_mirror_oneArc : ∀ (x : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected (reflectHalfEdge stage13Candidate) ⟨x, s⟩ → OneArcOn (lapIter 13 blank) (reflectHalfEdge stage13Candidate) x := by
  obtain ⟨_, _, _, hodd, _⟩ := stage13_candidate_residual
  exact oneArcOn_of_connected_of_odd (lapIter 13 blank) (visitedIter 13 blank emptyVisited) (originIter 13 0)
    (reflectHalfEdge stage13Candidate) (stageCertificate blank blank_blockAligned 13)
    (odd_of_connected_reflect (lapIter 13 blank) stage13Candidate stage13_field_reflInvariant hodd)

/-- **No cell is a cancelling both-arcs cell of δ** (`pairChange_not_bothArcs`, the both-arcs case treated
explicitly). -/
theorem stage13Change_not_bothArcs : ∀ x : Cell, ¬ bothArcs stage13Change x := by
  obtain ⟨_, _, habove, hodd, _⟩ := stage13_candidate_residual
  exact pairChange_not_bothArcs (lapIter 13 blank) (visitedIter 13 blank emptyVisited) (originIter 13 0)
    stage13Candidate stage13_field_reflInvariant (stageCertificate blank blank_blockAligned 13) habove hodd

/-- **The toggle mask of δ is the set of supporting cells** (`changeMask_iff_exists_side_eq_one`). -/
theorem stage13Change_changeMask_iff : ∀ x : Cell, changeMask stage13Change x ↔ ∃ s : Side, stage13Change ⟨x, s⟩ = 1 :=
  fun x => changeMask_iff_exists_side_eq_one (lapIter 13 blank) stage13Change x
    (AdmissibleChange.arc_constant stage13Change_admissible) (stage13Change_not_bothArcs x)

/-- **δ is 1 on exactly one entry side of a supporting cell** (`entry_sides_of_changeMask`). -/
theorem stage13Change_entry_sides : ∀ (x : Cell) (s : Side), ((tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨x, s⟩ ∨ (tiling (lapIter 13 blank)).CurveConnected (reflectHalfEdge stage13Candidate) ⟨x, s⟩) → (stage13Change ⟨x, (entryPair (oddColour x)).1⟩ = 1 ∧ stage13Change ⟨x, (entryPair (oddColour x)).2⟩ = 0) ∨ (stage13Change ⟨x, (entryPair (oddColour x)).1⟩ = 0 ∧ stage13Change ⟨x, (entryPair (oddColour x)).2⟩ = 1) :=
  fun x s h => entry_sides_of_changeMask stage13Change x
    ((stage13Change_changeMask_iff x).mpr ⟨s, (stage13Change_eq_one_iff ⟨x, s⟩).mpr h⟩)

/-- **δ is 0 on both entry sides of every other cell** (`pairChange_entry_sides_off`). -/
theorem stage13Change_entry_sides_off : ∀ x : Cell, (∀ s : Side, ¬ (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨x, s⟩ ∧ ¬ (tiling (lapIter 13 blank)).CurveConnected (reflectHalfEdge stage13Candidate) ⟨x, s⟩) → stage13Change ⟨x, (entryPair (oddColour x)).1⟩ = 0 ∧ stage13Change ⟨x, (entryPair (oddColour x)).2⟩ = 0 :=
  pairChange_entry_sides_off (lapIter 13 blank) stage13Candidate

/-! ## Part III — the corner condition, the run equations and the half-column equations -/

/-- **Corner cells of V reflect to corner cells** (`isCornerCell_reflect`). -/
theorem stage13_isCornerCell_reflect : ∀ x : Cell, IsCornerCell (visitedIter 13 blank emptyVisited) x → IsCornerCell (visitedIter 13 blank emptyVisited) (reflectCell x) :=
  isCornerCell_reflect (visitedIter 13 blank emptyVisited) stage13_visited_reflInvariant

/-- **δ vanishes on every side of every corner cell of V** (`pairChange_corner_zero`, from the reviewed corner-free
clause, transported to ςK). -/
theorem stage13Change_corner_zero : ∀ x : Cell, IsCornerCell (visitedIter 13 blank emptyVisited) x → ∀ s : Side, stage13Change ⟨x, s⟩ = 0 := by
  obtain ⟨_, _, _, _, hcorner⟩ := stage13_candidate_residual
  exact pairChange_corner_zero (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Candidate
    stage13_field_reflInvariant stage13_visited_reflInvariant hcorner

/-- **Every maximal column run** has parity 0 (`columnChangeParity_run_eq_zero`). -/
theorem stage13Change_column_run : ∀ (L : Nat) (j y₀ : Int), MaximalColumnRun (visitedIter 13 blank emptyVisited) j y₀ L → columnChangeParity (lapIter 13 blank) stage13Change j y₀ L = 0 :=
  columnChangeParity_run_eq_zero (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Change
    stage13Change_admissible stage13Change_not_bothArcs stage13Change_support_odd

/-- **Every maximal row run** has parity 0 (`rowChangeParity_run_eq_zero`). -/
theorem stage13Change_row_run : ∀ (L : Nat) (x₀ y : Int), MaximalRowRun (visitedIter 13 blank emptyVisited) x₀ y L → rowChangeParity (lapIter 13 blank) stage13Change x₀ y L = 0 :=
  rowChangeParity_run_eq_zero (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Change
    stage13Change_admissible stage13Change_not_bothArcs stage13Change_support_odd

/-- **The half-column equations, stronger form**, for every column u (`columnChangeParity_half_column_eq_zero`). -/
theorem stage13Change_half_column : ∀ (u : Int) (L : Nat), visitedIter 13 blank emptyVisited (u, (L : Int)) = false → columnChangeParity (lapIter 13 blank) stage13Change u 0 L = 0 :=
  columnChangeParity_half_column_eq_zero (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Change
    stage13Change_admissible stage13Change_zero_of_meetsLine stage13Change_not_bothArcs stage13Change_support_odd

/-- **The registered family**: the half-column equations for even u ≠ 0 (a consequence of the stronger form, stated
apart from it). -/
theorem stage13Change_even_half_column : ∀ (u : Int) (L : Nat), u % 2 = 0 → u ≠ 0 → visitedIter 13 blank emptyVisited (u, (L : Int)) = false → columnChangeParity (lapIter 13 blank) stage13Change u 0 L = 0 :=
  fun u L _ _ hv => stage13Change_half_column u L hv

/-! ## Part IV — the zero-forcing propositions and their refutation -/

/-- **C13 ε**: admissible, reflection-invariant, and zero on every component meeting the mirror line. -/
def C13 (ε : Labels) : Prop := AdmissibleChange (lapIter 13 blank) (visitedIter 13 blank emptyVisited) ε ∧ (∀ q : LatticeHalfEdge, ε (reflectHalfEdge q) = ε q) ∧ (∀ q : LatticeHalfEdge, MeetsLine (tiling (lapIter 13 blank)) q → ε q = 0)

/-- **Z13 ε**: every maximal-column-run and every maximal-row-run parity equation. -/
def Z13 (ε : Labels) : Prop := (∀ (L : Nat) (j y₀ : Int), MaximalColumnRun (visitedIter 13 blank emptyVisited) j y₀ L → columnChangeParity (lapIter 13 blank) ε j y₀ L = 0) ∧ (∀ (L : Nat) (x₀ y : Int), MaximalRowRun (visitedIter 13 blank emptyVisited) x₀ y L → rowChangeParity (lapIter 13 blank) ε x₀ y L = 0)

/-- **HC13 ε**: the half-column equations for every even nonzero column u. -/
def HC13 (ε : Labels) : Prop := ∀ (u : Int) (L : Nat), u % 2 = 0 → u ≠ 0 → visitedIter 13 blank emptyVisited (u, (L : Int)) = false → columnChangeParity (lapIter 13 blank) ε u 0 L = 0

/-- **Cor13 ε**: ε vanishes on every side of every corner cell of V. -/
def Cor13 (ε : Labels) : Prop := ∀ x : Cell, IsCornerCell (visitedIter 13 blank emptyVisited) x → ∀ s : Side, ε ⟨x, s⟩ = 0

/-- δ satisfies C13. -/
theorem stage13Change_C13 : C13 stage13Change :=
  ⟨stage13Change_admissible, stage13Change_reflect, stage13Change_zero_of_meetsLine⟩

/-- δ satisfies Z13. -/
theorem stage13Change_Z13 : Z13 stage13Change :=
  ⟨stage13Change_column_run, stage13Change_row_run⟩

/-- δ satisfies HC13. -/
theorem stage13Change_HC13 : HC13 stage13Change :=
  stage13Change_even_half_column

/-- δ satisfies Cor13. -/
theorem stage13Change_Cor13 : Cor13 stage13Change :=
  stage13Change_corner_zero

/-- **The bundled counterexample**: δ satisfies C13, Z13, HC13 and Cor13 and is not the zero change. -/
theorem stage13_zero_forcing_counterexample : C13 stage13Change ∧ Z13 stage13Change ∧ HC13 stage13Change ∧ Cor13 stage13Change ∧ stage13Change ≠ (fun _ => 0) :=
  ⟨stage13Change_C13, stage13Change_Z13, stage13Change_HC13, stage13Change_Cor13, stage13Change_ne_zero⟩

/-- **Universal zero forcing by the run equations fails over the family C13 at stage 13.** -/
theorem stage13_not_zero_forcing_runs : ¬ (∀ ε : Labels, C13 ε → Z13 ε → ε = (fun _ => 0)) :=
  fun h => stage13Change_ne_zero (h stage13Change stage13Change_C13 stage13Change_Z13)

/-- **Universal zero forcing by the run, half-column and corner families fails over the family C13 at stage 13.** -/
theorem stage13_not_zero_forcing_all : ¬ (∀ ε : Labels, C13 ε → Z13 ε → HC13 ε → Cor13 ε → ε = (fun _ => 0)) :=
  fun h => stage13Change_ne_zero
    (h stage13Change stage13Change_C13 stage13Change_Z13 stage13Change_HC13 stage13Change_Cor13)

/-! ## Part V — the certified alternative and the unchanged data -/

/-- **σ′**: the changed field of δ (the reviewed `changedField`). -/
noncomputable def stage13Alternative : SymbolField := changedField (lapIter 13 blank) stage13Change

/-- **σ′ ≠ σ** (the reviewed `symmetric_alternative_of_not_meetsLine`). -/
theorem stage13Alternative_ne : stage13Alternative ≠ lapIter 13 blank := by
  show changedField (lapIter 13 blank) (pairChange (lapIter 13 blank) stage13Candidate) ≠ lapIter 13 blank
  obtain ⟨_, _, _, _, _, hne⟩ := symmetric_alternative_of_not_meetsLine stage13_field_reflInvariant
    stage13_visited_reflInvariant (stageCertificate blank blank_blockAligned 13) stage13_candidate_stageAnchorFree
    stage13_candidate_not_meetsLine
  exact hne

/-- **σ′ is reflection-invariant** (`symmetric_alternative_of_not_meetsLine`). -/
theorem stage13Alternative_reflInvariant : ReflInvariant stage13Alternative := by
  show ReflInvariant (changedField (lapIter 13 blank) (pairChange (lapIter 13 blank) stage13Candidate))
  obtain ⟨hrefl, _, _, _, _, _⟩ := symmetric_alternative_of_not_meetsLine stage13_field_reflInvariant
    stage13_visited_reflInvariant (stageCertificate blank blank_blockAligned 13) stage13_candidate_stageAnchorFree
    stage13_candidate_not_meetsLine
  exact hrefl

/-- **σ′ has the full rotor field of σ** (`symmetric_alternative_of_not_meetsLine`). -/
theorem stage13Alternative_rotor : ∀ x : Cell, rotorOf (stage13Alternative x) = rotorOf (lapIter 13 blank x) := by
  show ∀ x : Cell, rotorOf (changedField (lapIter 13 blank) (pairChange (lapIter 13 blank) stage13Candidate) x) =
    rotorOf (lapIter 13 blank x)
  obtain ⟨_, hrot, _, _, _, _⟩ := symmetric_alternative_of_not_meetsLine stage13_field_reflInvariant
    stage13_visited_reflInvariant (stageCertificate blank blank_blockAligned 13) stage13_candidate_stageAnchorFree
    stage13_candidate_not_meetsLine
  exact hrot

/-- **σ′ has the tiling of σ** (`symmetric_alternative_of_not_meetsLine`). -/
theorem stage13Alternative_tiling : tiling stage13Alternative = tiling (lapIter 13 blank) := by
  show tiling (changedField (lapIter 13 blank) (pairChange (lapIter 13 blank) stage13Candidate)) =
    tiling (lapIter 13 blank)
  obtain ⟨_, _, htil, _, _, _⟩ := symmetric_alternative_of_not_meetsLine stage13_field_reflInvariant
    stage13_visited_reflInvariant (stageCertificate blank blank_blockAligned 13) stage13_candidate_stageAnchorFree
    stage13_candidate_not_meetsLine
  exact htil

/-- **σ′ has the full stored stage record of σ for V**, the dependent fields included
(`symmetric_alternative_of_not_meetsLine`). -/
theorem stage13Alternative_stageRecord : stageRecord stage13Alternative (visitedIter 13 blank emptyVisited) = stageRecord (lapIter 13 blank) (visitedIter 13 blank emptyVisited) := by
  show stageRecord (changedField (lapIter 13 blank) (pairChange (lapIter 13 blank) stage13Candidate))
      (visitedIter 13 blank emptyVisited) =
    stageRecord (lapIter 13 blank) (visitedIter 13 blank emptyVisited)
  obtain ⟨_, _, _, hrec, _, _⟩ := symmetric_alternative_of_not_meetsLine stage13_field_reflInvariant
    stage13_visited_reflInvariant (stageCertificate blank blank_blockAligned 13) stage13_candidate_stageAnchorFree
    stage13_candidate_not_meetsLine
  exact hrec

/-- **The stage-13 origin label is 1**, derived from the reviewed `originIter_odd`; the oddness of 13 is the first
clause of the reviewed occurrence `blankResidualOccurrence_thirteen`. -/
theorem stage13_origin_label : originIter 13 0 = 1 := by
  obtain ⟨hodd13, _⟩ := blankResidualOccurrence_thirteen
  exact originIter_odd 13 hodd13

/-- **A certificate of σ′ with the same visited-set parameter V and the same origin label**, whose label at every
half-edge is the stage-13 certificate's label plus δ, hence flipped at p and at ςp
(`symmetric_alternative_of_not_meetsLine` with `stageCertificate blank blank_blockAligned 13`). -/
theorem stage13Alternative_certificate : ∃ C' : Certificate stage13Alternative (visitedIter 13 blank emptyVisited) (originIter 13 0), (∀ q : LatticeHalfEdge, C'.τ q = (stageCertificate blank blank_blockAligned 13).τ q + stage13Change q) ∧ C'.τ stage13Candidate = (stageCertificate blank blank_blockAligned 13).τ stage13Candidate + 1 ∧ C'.τ (reflectHalfEdge stage13Candidate) = (stageCertificate blank blank_blockAligned 13).τ (reflectHalfEdge stage13Candidate) + 1 := by
  obtain ⟨_, _, _, _, ⟨C', hC', hp, hq, _, _⟩, _⟩ := symmetric_alternative_of_not_meetsLine
    stage13_field_reflInvariant stage13_visited_reflInvariant (stageCertificate blank blank_blockAligned 13)
    stage13_candidate_stageAnchorFree stage13_candidate_not_meetsLine
  exact ⟨C', hC', hp, hq⟩

end TurmiteLean.Parity
