import TurmiteLean.Parity.CandidateCriterion
import TurmiteLean.Parity.LapPreservation
import TurmiteLean.Parity.PrefixPresentation
import TurmiteLean.Parity.FiniteProjection

/-!
# The finiteness claim of C2, made precise: exact finite cell lists and a finite-list reformulation

Item 4 of the c2-criterion commission. Exact finite lists (`∀ x, P x ↔ x ∈ L`) EXIST for the four domains of the
comparisons of L7″ (`candidateCriterion`):

* the common visited set (`exists_visited_list`, a duplicate-free form `exists_nodup_visited_list`), from the reviewed
  `visited_finite` at the return time and `W_returnTime_visited`;
* the cells passed exactly once at stage j and at stage j + 1 (`exists_countOne_list`, `exists_countOne_next_list`),
  from the reviewed finite origin curve: `originCells_finite` with `finiteOrigin_iter`;
* the candidate's Π-domain (`exists_piDom_list`). Π is NOT assumed finite, nor contained in the visited set: every
  cell of it lies on a companion of the stage j + 1 (`piDom_companionCell_succ`, through the bridge
  `observeArcs_eq_stageRecord`, the reviewed `stageRecord_piDom` and `lapIter_succ'`), and the companion cells are
  finite by the reviewed `companionCells_finite` (`PrefixPresentation.lean`: finitely many attachment sites, four sides
  each, every curve component finite by `component_finite_of_finiteRotorSupport`) at the finite rotor support of the
  stage j + 1 (`finiteRotorSupport_iter`).

`CriterionLists R o j L L1 L2 LPi` is the four comparisons over four given lists; under exact presentation hypotheses
it is the right-hand side of L7″ (`criterionLists_iff`), so `candidateCriterion_lists` restates C2 over the lists, and
`exists_criterion_lists` supplies presentations. The comparison proposition depends on the lists only through their
members: `criterionLists_congr` (any member-equivalent lists), `criterionLists_perm` (reordering) and
`criterionLists_dup`, `criterionLists_dup_countOne`, `criterionLists_dup_countOne_next`, `criterionLists_dup_piDom`
(duplicating an entry of each list).

Scope. These are CLASSICAL EXISTENCE theorems: the exact lists are obtained by `Classical.propDecidable` filters of
covering lists (`exists_exact_list_of_cover`) and from existential finiteness facts; they are not an executable
candidate-domain generator, and they resolve neither U1 (an executable representation of the record) nor U2. The
indices i and j are semantic theorem parameters, not newly permitted inputs to a parity-recovery rule; nothing here
enumerates candidates or replays the blank walk.
-/

namespace TurmiteLean.Parity

/-! ## Generic finite-list facts -/

/-- A finite subtype of cells gives a list covering the predicate. -/
theorem exists_list_of_finitePorts {P : Cell → Prop} (h : FinitePorts {x : Cell // P x}) :
    ∃ L : List Cell, ∀ x : Cell, P x → x ∈ L := by
  obtain ⟨ports, hports⟩ := h
  exact ⟨ports.map Subtype.val, fun x hx => List.mem_map.mpr ⟨⟨x, hx⟩, hports ⟨x, hx⟩, rfl⟩⟩

open Classical in
/-- **An exact list from a covering list**, by a classical filter (`Classical.propDecidable`): a classical existence
proof, not a generator. -/
theorem exists_exact_list_of_cover {P : Cell → Prop} (L : List Cell) (hcov : ∀ x : Cell, P x → x ∈ L) :
    ∃ L' : List Cell, ∀ x : Cell, P x ↔ x ∈ L' :=
  ⟨L.filter (fun x => decide (P x)), fun x =>
    ⟨fun hx => List.mem_filter.mpr ⟨hcov x hx, decide_eq_true hx⟩,
      fun h => of_decide_eq_true (List.mem_filter.mp h).2⟩⟩

/-! ## The four exact lists -/

/-- **The visited set at the blank return i has an exact finite list** (`visited_finite` at the return time,
`W_returnTime_visited`). -/
theorem exists_visited_list (i : Nat) :
    ∃ L : List Cell, ∀ x : Cell, visitedIter i blank emptyVisited x = true ↔ x ∈ L := by
  obtain ⟨L, _, hL⟩ := visited_finite blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
  refine ⟨L, fun x => ?_⟩
  rw [← W_returnTime_visited blank blank_blockAligned i]
  exact hL x

/-- A duplicate-free exact list of the visited set (`exists_nodup_presentation`). -/
theorem exists_nodup_visited_list (i : Nat) :
    ∃ L : List Cell, L.Nodup ∧ ∀ x : Cell, visitedIter i blank emptyVisited x = true ↔ x ∈ L := by
  obtain ⟨L, hL⟩ := exists_visited_list i
  obtain ⟨L', hnd, _, hmem⟩ := exists_nodup_presentation L
  exact ⟨L', hnd, fun x => (hL x).trans (hmem x).symm⟩

/-- **The cells passed exactly once at stage j have an exact finite list**: they are origin-curve cells
(`0 < visitCount`), a finite set by `originCells_finite` with `finiteOrigin_iter`. -/
theorem exists_countOne_list (j : Nat) :
    ∃ L : List Cell, ∀ x : Cell, visitCount (lapIter j blank) x = 1 ↔ x ∈ L := by
  obtain ⟨L, hL⟩ := exists_list_of_finitePorts
    (originCells_finite (lapIter j blank) (finiteOrigin_iter j blank blank_blockAligned.finiteRotorSupport))
  exact exists_exact_list_of_cover L (fun x hx => hL x (Nat.lt_of_lt_of_eq Nat.zero_lt_one hx.symm))

/-- **The cells passed exactly once at stage j + 1**: `exists_countOne_list` at j + 1. -/
theorem exists_countOne_next_list (j : Nat) :
    ∃ L : List Cell, ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ L :=
  exists_countOne_list (j + 1)

/-- **The candidate's Π-domain lies on the companions of the stage j + 1**: the bridge `observeArcs_eq_stageRecord`,
the reviewed `stageRecord_piDom` (companions attached by the lap of `lapSymbols (lapIter j blank)`) and
`lapIter_succ'`. -/
theorem piDom_companionCell_succ (j : Nat) (x : Cell) (hx : (observeArcs blank j).erase.PiDom x) :
    CompanionCell (lapIter (j + 1) blank) x := by
  rw [lapIter_succ' j blank]
  rw [observeArcs_eq_stageRecord blank j] at hx
  exact stageRecord_piDom _ _ x hx

/-- **The candidate's Π-domain has an exact finite list.** Not assumed finite and not assumed inside the visited set:
it lies on the companion cells of the stage j + 1 (`piDom_companionCell_succ`), finite by the reviewed
`companionCells_finite` at the finite rotor support of that stage (`finiteRotorSupport_iter`). -/
theorem exists_piDom_list (j : Nat) :
    ∃ L : List Cell, ∀ x : Cell, (observeArcs blank j).erase.PiDom x ↔ x ∈ L := by
  obtain ⟨L, hL⟩ := exists_list_of_finitePorts
    (companionCells_finite (lapIter (j + 1) blank)
      (finiteRotorSupport_iter (j + 1) blank blank_blockAligned.finiteRotorSupport))
  exact exists_exact_list_of_cover L (fun x hx => hL x (piDom_companionCell_succ j x hx))

/-! ## The finite-list reformulation of C2 -/

/-- **The four comparisons of C2 over four lists** L (rotor lookup against T_j), L1 (F0 against stage j), L2 (F1
against stage j + 1) and LPi (stored π against T_j, at each cell of R's Π-domain). -/
def CriterionLists (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (j : Nat)
    (L L1 L2 LPi : List Cell) : Prop :=
  (∀ x ∈ L, R.rotorLookup o x = rotorOf (lapIter j blank x)) ∧
    (∀ x ∈ L1, (R.F0 x ↔ Exchanged (lapIter j blank) x)) ∧
    (∀ x ∈ L2, (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) ∧
    (∀ x ∈ LPi, ∀ hx : R.erase.PiDom x, R.π ⟨x, hx⟩ = parity (lapIter j blank x))

/-- **The list form is the right-hand side of L7″** under exact presentations of the four domains. -/
theorem criterionLists_iff (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (L L1 L2 LPi : List Cell) (hL : ∀ x : Cell, visitedIter i blank emptyVisited x = true ↔ x ∈ L)
    (hL1 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 ↔ x ∈ L1)
    (hL2 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ L2)
    (hLPi : ∀ x : Cell, (observeArcs blank j).erase.PiDom x ↔ x ∈ LPi) :
    CriterionLists R o j L L1 L2 LPi ↔
      ((∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x)) ∧
        (∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) ∧
        (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 → (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) ∧
        (∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
          R.π ⟨x, hx⟩ = parity (lapIter j blank x))) :=
  ⟨fun h => ⟨fun x hx => h.1 x ((hL x).mp hx), fun x hx => h.2.1 x ((hL1 x).mp hx),
      fun x hx => h.2.2.1 x ((hL2 x).mp hx), fun x hx => h.2.2.2 x ((hLPi x).mp hx)⟩,
    fun h => ⟨fun x hx => h.1 x ((hL x).mpr hx), fun x hx => h.2.1 x ((hL1 x).mpr hx),
      fun x hx => h.2.2.1 x ((hL2 x).mpr hx), fun x hx => h.2.2.2 x ((hLPi x).mpr hx)⟩⟩

/-- **C2 over finite lists**: under the hypotheses of L7″ and exact presentations of the four domains, candidate
realisation with oracle correctness at j is the list comparison (`candidateCriterion`, `criterionLists_iff`). -/
theorem candidateCriterion_lists (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited) (L L1 L2 LPi : List Cell)
    (hL : ∀ x : Cell, visitedIter i blank emptyVisited x = true ↔ x ∈ L)
    (hL1 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 ↔ x ∈ L1)
    (hL2 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ L2)
    (hLPi : ∀ x : Cell, (observeArcs blank j).erase.PiDom x ↔ x ∈ LPi) :
    (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o) ↔
      CriterionLists R o j L L1 L2 LPi :=
  (candidateCriterion i j R o hR ho hV).trans (criterionLists_iff i j R o L L1 L2 LPi hL hL1 hL2 hLPi).symm

/-- **Exact presentations exist** for the four domains (classically; not a generator). -/
theorem exists_criterion_lists (i j : Nat) :
    ∃ L L1 L2 LPi : List Cell,
      (∀ x : Cell, visitedIter i blank emptyVisited x = true ↔ x ∈ L) ∧
        (∀ x : Cell, visitCount (lapIter j blank) x = 1 ↔ x ∈ L1) ∧
        (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ L2) ∧
        (∀ x : Cell, (observeArcs blank j).erase.PiDom x ↔ x ∈ LPi) := by
  obtain ⟨L, hL⟩ := exists_visited_list i
  obtain ⟨L1, hL1⟩ := exists_countOne_list j
  obtain ⟨L2, hL2⟩ := exists_countOne_next_list j
  obtain ⟨LPi, hLPi⟩ := exists_piDom_list j
  exact ⟨L, L1, L2, LPi, hL, hL1, hL2, hLPi⟩

/-- **C2 over some finite lists**: under the hypotheses of L7″ there are exact presentations of the four domains for
which the criterion is the list comparison. -/
theorem candidateCriterion_exists_lists (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited) :
    ∃ L L1 L2 LPi : List Cell,
      (∀ x : Cell, visitedIter i blank emptyVisited x = true ↔ x ∈ L) ∧
        (∀ x : Cell, visitCount (lapIter j blank) x = 1 ↔ x ∈ L1) ∧
        (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ L2) ∧
        (∀ x : Cell, (observeArcs blank j).erase.PiDom x ↔ x ∈ LPi) ∧
        ((RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o) ↔
          CriterionLists R o j L L1 L2 LPi) := by
  obtain ⟨L, L1, L2, LPi, hL, hL1, hL2, hLPi⟩ := exists_criterion_lists i j
  exact ⟨L, L1, L2, LPi, hL, hL1, hL2, hLPi, candidateCriterion_lists i j R o hR ho hV L L1 L2 LPi hL hL1 hL2 hLPi⟩

/-! ## Invariance under the presentation -/

/-- **Only the members matter**: member-equivalent lists give the same comparison proposition. -/
theorem criterionLists_congr (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (j : Nat)
    {L L' L1 L1' L2 L2' LPi LPi' : List Cell} (hL : ∀ x : Cell, x ∈ L ↔ x ∈ L')
    (hL1 : ∀ x : Cell, x ∈ L1 ↔ x ∈ L1') (hL2 : ∀ x : Cell, x ∈ L2 ↔ x ∈ L2')
    (hLPi : ∀ x : Cell, x ∈ LPi ↔ x ∈ LPi') :
    CriterionLists R o j L L1 L2 LPi ↔ CriterionLists R o j L' L1' L2' LPi' :=
  ⟨fun h => ⟨fun x hx => h.1 x ((hL x).mpr hx), fun x hx => h.2.1 x ((hL1 x).mpr hx),
      fun x hx => h.2.2.1 x ((hL2 x).mpr hx), fun x hx => h.2.2.2 x ((hLPi x).mpr hx)⟩,
    fun h => ⟨fun x hx => h.1 x ((hL x).mp hx), fun x hx => h.2.1 x ((hL1 x).mp hx),
      fun x hx => h.2.2.1 x ((hL2 x).mp hx), fun x hx => h.2.2.2 x ((hLPi x).mp hx)⟩⟩

/-- **Reordering** the presentations does not change the comparison proposition (`List.Perm.mem_iff`). -/
theorem criterionLists_perm (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (j : Nat)
    {L L' L1 L1' L2 L2' LPi LPi' : List Cell} (hL : L.Perm L') (hL1 : L1.Perm L1') (hL2 : L2.Perm L2')
    (hLPi : LPi.Perm LPi') :
    CriterionLists R o j L L1 L2 LPi ↔ CriterionLists R o j L' L1' L2' LPi' :=
  criterionLists_congr R o j (fun _ => hL.mem_iff) (fun _ => hL1.mem_iff) (fun _ => hL2.mem_iff)
    (fun _ => hLPi.mem_iff)

/-- Adding a duplicate entry does not change the members. -/
theorem mem_cons_iff_of_mem {y : Cell} {L : List Cell} (hy : y ∈ L) (x : Cell) : x ∈ y :: L ↔ x ∈ L :=
  ⟨fun h => (List.mem_cons.mp h).elim (fun e => e ▸ hy) id, List.mem_cons_of_mem y⟩

/-- **Duplicating an entry of the visited-set list** does not change the comparison proposition. -/
theorem criterionLists_dup (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (j : Nat)
    {y : Cell} {L L1 L2 LPi : List Cell} (hy : y ∈ L) :
    CriterionLists R o j (y :: L) L1 L2 LPi ↔ CriterionLists R o j L L1 L2 LPi :=
  criterionLists_congr R o j (mem_cons_iff_of_mem hy) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- **Duplicating an entry of the stage-j count-one list.** -/
theorem criterionLists_dup_countOne (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (j : Nat)
    {y : Cell} {L L1 L2 LPi : List Cell} (hy : y ∈ L1) :
    CriterionLists R o j L (y :: L1) L2 LPi ↔ CriterionLists R o j L L1 L2 LPi :=
  criterionLists_congr R o j (fun _ => Iff.rfl) (mem_cons_iff_of_mem hy) (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- **Duplicating an entry of the stage-(j + 1) count-one list.** -/
theorem criterionLists_dup_countOne_next (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (j : Nat)
    {y : Cell} {L L1 L2 LPi : List Cell} (hy : y ∈ L2) :
    CriterionLists R o j L L1 (y :: L2) LPi ↔ CriterionLists R o j L L1 L2 LPi :=
  criterionLists_congr R o j (fun _ => Iff.rfl) (fun _ => Iff.rfl) (mem_cons_iff_of_mem hy) (fun _ => Iff.rfl)

/-- **Duplicating an entry of the Π-domain list.** -/
theorem criterionLists_dup_piDom (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (j : Nat)
    {y : Cell} {L L1 L2 LPi : List Cell} (hy : y ∈ LPi) :
    CriterionLists R o j L L1 L2 (y :: LPi) ↔ CriterionLists R o j L L1 L2 LPi :=
  criterionLists_congr R o j (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (mem_cons_iff_of_mem hy)

end TurmiteLean.Parity
