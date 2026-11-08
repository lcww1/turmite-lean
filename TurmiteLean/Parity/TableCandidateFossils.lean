import TurmiteLean.Parity.TableFossils
import TurmiteLean.Parity.TableCandidateCurves

/-!
# Effective companion tracing, item 6: the generated domains of a candidate and the C2 plug

Item 6 of the m6-companion-tracing commission. The adopted M2 construction is continued within its recorded scope; everything is defined and proved
symbolically: no trajectory or concrete candidate is evaluated, and no synthetic witness, Golly run, extraction
or validation rerun is involved.

For a snapshot `c` in the reviewed blank replay's candidate list, the fossil pipeline of item 5 runs on
`tableOfSnapshot c.2` (the snapshot's finite symbol table only). The actual odd return index j is DERIVED inside the
proofs by the reviewed `blankReplay_candidate_sound_general` (no index, record, oracle or correctness proof is an
input), and its symbols conjunct with `W_returnTime_symbols` identifies the decoded table with `lapIter j blank`; the
j + 1 timestamp is the reviewed `lapIter_succ'`, and the actual-history bridge `observeArcs_eq_stageRecord` turns the
record's Π domain into the stage record's.

`candidate_fossils`: a complete run supplies Γ_j, the stage j + 1 table, Γ_{j+1}, the two count-one domains, the fossil
arcs at j + 1 (the field `(observeArcs blank j).arcsFos`), the fossil cells at j + 1, and an exact duplicate-free
presentation of `(observeArcs blank j).erase.PiDom`; the candidate's visited-set presentation
`visitedIter j blank emptyVisited x = true ↔ x ∈ D₀` is DERIVED from the visited conjunct of replay soundness with
`W_returnTime_visited`, not from the geometry generator. `candidate_fossils_criterion` replaces the assumed list
presentations of the reviewed C2 corollary by the generated Π list and the derived visited list D₀; the genuine
semantic hypotheses (`RealisesArcs R blank i`, `RotorOracleCorrect`, the visited-set equality) stay explicit THEOREM
hypotheses.

No stored-record field is read and no external oracle question is asked by any construction, so no log of questions
is introduced. C2 is not operationally applied: `CriterionLists` stays a proposition and nothing decides it. Not done
here: operational C2 filtering, procedure P, achievement (c), any claim about Λ's cardinality, parity recovery,
empirical execution, residual elimination, Addendum 4.
-/

namespace TurmiteLean.Parity

/-! ## Item 6: the generated domains of a candidate, and the C2 plug -/

/-- **The fossil domains of a generated candidate**: for a snapshot in the blank replay's candidate list and a
complete fossil run on its symbol table, there is an odd return index j (DERIVED by the reviewed replay soundness,
not supplied) with the candidate time T_j such that: r₁ describes Γ_j; the lap table decodes to the stage j + 1;
r₂ describes Γ_{j+1}; the two count-one lists are the count-one domains at j and j + 1; the collected arcs are the
fossil arcs at j + 1, i.e. the field `(observeArcs blank j).arcsFos`; the cell collection is the companion cells at
j + 1; the Π list is an exact duplicate-free presentation of `(observeArcs blank j).erase.PiDom`; and the visited
set at j is exactly the replay's domain list (from replay soundness, not from the geometry). -/
theorem candidate_fossils (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      DescribesOrigin (lapIter j blank) r₁ ∧
      tableSymbols F₁ = lapIter (j + 1) blank ∧
      DescribesOrigin (lapIter (j + 1) blank) r₂ ∧
      (∀ x : Cell, visitCount (lapIter j blank) x = 1 ↔ x ∈ traceCountOne r₁) ∧
      (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ traceCountOne r₂) ∧
      (∀ a : StoredArc, a ∈ tableCompanionArcs rs ↔
        arcsOf (tiling (lapIter (j + 1) blank)) (OnCompanion (lapIter (j + 1) blank)) a) ∧
      (∀ a : StoredArc, a ∈ tableCompanionArcs rs ↔ (observeArcs blank j).arcsFos a) ∧
      (∀ x : Cell, x ∈ tableCompanionCells rs ↔ CompanionCell (lapIter (j + 1) blank) x) ∧
      (∀ x : Cell, (observeArcs blank j).erase.PiDom x ↔ x ∈ pi) ∧ pi.Nodup ∧
      (∀ x : Cell, visitedIter j blank emptyVisited x = true ↔ x ∈ D₀) := by
  obtain ⟨j, hj, ht, hvis, hsym, _, _⟩ := blankReplay_candidate_sound_general D₀ c hc
  have hσ : tableSymbols (tableOfSnapshot c.2) = lapIter j blank := by
    rw [tableOfSnapshot_symbols, hsym, W_returnTime_symbols blank blank_blockAligned j]
  obtain ⟨hd₁, hF₁, hd₂, _, _, _, _, harcs, hcells, _, hnd, hpi⟩ :=
    tableFossilPipeline_complete_spec _ fuel r₁ F₁ r₂ sites rs pi hp
  rw [hσ, ← lapIter_succ' j blank] at hF₁ hd₂ harcs hcells
  rw [hσ] at hd₁ hpi
  refine ⟨j, hj, ht, hd₁, hF₁, hd₂, fun x => (hd₁.countOne x).symm, fun x => (hd₂.countOne x).symm, harcs, ?_,
    hcells, ?_, hnd, ?_⟩
  · intro a
    show a ∈ tableCompanionArcs rs ↔
      arcsOf (tiling (lapIter (j + 1) blank)) (OnCompanion (lapIter (j + 1) blank)) a
    exact harcs a
  · intro x
    rw [observeArcs_eq_stageRecord blank j]
    exact (hpi (visitedIter j blank emptyVisited) x).symm
  · intro x
    rw [← W_returnTime_visited blank blank_blockAligned j]
    exact hvis x

/-- **The timestamps against the actual walker**: Γ of the walker's symbols at T_j, the lap table and Γ at T_{j+1},
the fossil arcs and cells in the walker's symbols at T_{j+1}, and the walker's visited set at T_j (the reviewed
`W_returnTime_symbols` at j and j + 1, `W_returnTime_visited` at j). -/
theorem candidate_fossils_walker (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      DescribesOrigin (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols r₁ ∧
      tableSymbols F₁ = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (j + 1))).symbols ∧
      DescribesOrigin (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (j + 1))).symbols r₂ ∧
      (∀ a : StoredArc, a ∈ tableCompanionArcs rs ↔
        arcsOf (tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (j + 1))).symbols)
          (OnCompanion (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (j + 1))).symbols) a) ∧
      (∀ x : Cell, x ∈ tableCompanionCells rs ↔
        CompanionCell (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (j + 1))).symbols x) ∧
      (∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔ x ∈ D₀) := by
  obtain ⟨j, hj, ht, hd₁, hF₁, hd₂, _, _, harcs, _, hcells, _, _, hvis⟩ :=
    candidate_fossils D₀ c hc fuel r₁ F₁ r₂ sites rs pi hp
  refine ⟨j, hj, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [W_returnTime_symbols blank blank_blockAligned j]
    exact hd₁
  · rw [W_returnTime_symbols blank blank_blockAligned (j + 1)]
    exact hF₁
  · rw [W_returnTime_symbols blank blank_blockAligned (j + 1)]
    exact hd₂
  · rw [W_returnTime_symbols blank blank_blockAligned (j + 1)]
    exact harcs
  · rw [W_returnTime_symbols blank blank_blockAligned (j + 1)]
    exact hcells
  · rw [W_returnTime_visited blank blank_blockAligned j]
    exact hvis

/-- **Sufficient public fuel for a candidate**: beyond some fuel the fossil pipeline on the snapshot's table
completes, and every such run supplies the domains of `candidate_fossils` for the derived odd index j. -/
theorem candidate_fossils_exists_fuel (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ r₁ F₁ r₂ sites rs pi,
      tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi ∧
      ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
        DescribesOrigin (lapIter j blank) r₁ ∧
        tableSymbols F₁ = lapIter (j + 1) blank ∧
        DescribesOrigin (lapIter (j + 1) blank) r₂ ∧
        (∀ x : Cell, visitCount (lapIter j blank) x = 1 ↔ x ∈ traceCountOne r₁) ∧
        (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ traceCountOne r₂) ∧
        (∀ a : StoredArc, a ∈ tableCompanionArcs rs ↔
          arcsOf (tiling (lapIter (j + 1) blank)) (OnCompanion (lapIter (j + 1) blank)) a) ∧
        (∀ a : StoredArc, a ∈ tableCompanionArcs rs ↔ (observeArcs blank j).arcsFos a) ∧
        (∀ x : Cell, x ∈ tableCompanionCells rs ↔ CompanionCell (lapIter (j + 1) blank) x) ∧
        (∀ x : Cell, (observeArcs blank j).erase.PiDom x ↔ x ∈ pi) ∧ pi.Nodup ∧
        (∀ x : Cell, visitedIter j blank emptyVisited x = true ↔ x ∈ D₀) := by
  obtain ⟨N, hN⟩ := tableFossilPipeline_exists_fuel (tableOfSnapshot c.2)
  refine ⟨N, fun fuel hf => ?_⟩
  obtain ⟨r₁, F₁, r₂, sites, rs, pi, hp⟩ := hN fuel hf
  exact ⟨r₁, F₁, r₂, sites, rs, pi, hp, candidate_fossils D₀ c hc fuel r₁ F₁ r₂ sites rs pi hp⟩

/-- **The same over a completed exploration's positive list**: `R`, `ov` and `fuel₀` only NAME the domain list
`(exploration R ov fuel₀).positives`; no record field is read and no question is asked. -/
theorem candidate_fossils_observation (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel₀ : Nat) (c : Nat × BlankReplayState (dedupCells (exploration R ov fuel₀).positives))
    (hc : c ∈ (blankReplay (exploration R ov fuel₀).positives).candidates) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      DescribesOrigin (lapIter j blank) r₁ ∧
      tableSymbols F₁ = lapIter (j + 1) blank ∧
      DescribesOrigin (lapIter (j + 1) blank) r₂ ∧
      (∀ x : Cell, visitCount (lapIter j blank) x = 1 ↔ x ∈ traceCountOne r₁) ∧
      (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ traceCountOne r₂) ∧
      (∀ a : StoredArc, a ∈ tableCompanionArcs rs ↔
        arcsOf (tiling (lapIter (j + 1) blank)) (OnCompanion (lapIter (j + 1) blank)) a) ∧
      (∀ a : StoredArc, a ∈ tableCompanionArcs rs ↔ (observeArcs blank j).arcsFos a) ∧
      (∀ x : Cell, x ∈ tableCompanionCells rs ↔ CompanionCell (lapIter (j + 1) blank) x) ∧
      (∀ x : Cell, (observeArcs blank j).erase.PiDom x ↔ x ∈ pi) ∧ pi.Nodup ∧
      (∀ x : Cell, visitedIter j blank emptyVisited x = true ↔ x ∈ (exploration R ov fuel₀).positives) :=
  candidate_fossils _ c hc fuel r₁ F₁ r₂ sites rs pi hp

/-- **The C2 plug with the GENERATED Π list and the DERIVED visited list**: for the derived odd index j, under the
genuine semantic hypotheses of the reviewed L7″ (realisation and rotor-oracle correctness at i, the visited-set
equality), candidate realisation with oracle correctness at j is the list comparison over the replay's domain list
D₀, the two computed count-one lists and the computed Π list. No list presentation is assumed. -/
theorem candidate_fossils_criterion (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      ∀ (i : Nat) (R : StoredArcState) (o : {u : Cell // ¬ R.Material u} → Rotor),
        RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o →
        visitedIter j blank emptyVisited = visitedIter i blank emptyVisited →
        ((RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o) ↔
          CriterionLists R o j D₀ (traceCountOne r₁) (traceCountOne r₂) pi) := by
  obtain ⟨j, hj, ht, _, _, _, h1, h2, _, _, _, hpi, _, hvis⟩ := candidate_fossils D₀ c hc fuel r₁ F₁ r₂ sites rs pi hp
  refine ⟨j, hj, ht, fun i R o hR ho hV => ?_⟩
  have hL : ∀ x : Cell, visitedIter i blank emptyVisited x = true ↔ x ∈ D₀ := by
    intro x
    rw [← hV]
    exact hvis x
  exact candidateCriterion_lists i j R o hR ho hV D₀ (traceCountOne r₁) (traceCountOne r₂) pi hL h1 h2 hpi

/-- **The reviewed shape with only the Π list replaced**: for an arbitrary visited-set list `L` presented by
hypothesis, the comparison over `L`, the two computed count-one lists and the computed Π list. -/
theorem candidate_fossils_criterion_lists (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      ∀ (i : Nat) (R : StoredArcState) (o : {u : Cell // ¬ R.Material u} → Rotor),
        RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o →
        visitedIter j blank emptyVisited = visitedIter i blank emptyVisited →
        ∀ L : List Cell, (∀ x : Cell, visitedIter i blank emptyVisited x = true ↔ x ∈ L) →
          ((RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o) ↔
            CriterionLists R o j L (traceCountOne r₁) (traceCountOne r₂) pi) := by
  obtain ⟨j, hj, ht, _, _, _, h1, h2, _, _, _, hpi, _, _⟩ := candidate_fossils D₀ c hc fuel r₁ F₁ r₂ sites rs pi hp
  exact ⟨j, hj, ht, fun i R o hR ho hV L hL =>
    candidateCriterion_lists i j R o hR ho hV L (traceCountOne r₁) (traceCountOne r₂) pi hL h1 h2 hpi⟩

end TurmiteLean.Parity
