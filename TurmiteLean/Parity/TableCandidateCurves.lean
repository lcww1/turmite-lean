import TurmiteLean.Parity.TablePipeline
import TurmiteLean.Parity.BlankReplayObservation
import TurmiteLean.Parity.CriterionFinite

/-!
# Effective curve tracing, item 6: the two origin curves of a generated candidate

Item 6 of the m6-curve-tracing commission. For a snapshot `c` in the reviewed blank replay's candidate list
`(blankReplay D₀).candidates`, the pipeline of item 5 is run on `tableOfSnapshot c.2` — the snapshot's finite symbol
table only. The actual odd return index j is DERIVED inside the proofs by the reviewed soundness theorem
`blankReplay_candidate_sound_general` (no index is an input), and its symbols conjunct with the reviewed actual-history
bridge `W_returnTime_symbols` identifies the decoded table with the actual stage `lapIter j blank`. Then
(`candidate_curves`): the first trace describes Γ_j, the constructed lap table decodes to the actual stage at j + 1
(through the reviewed `lapIter_succ'`), the second trace describes Γ_{j+1}, and the two count-one lists are EXACTLY
the presentation hypotheses `hL1` and `hL2` of the reviewed `criterionLists_iff` / `candidateCriterion_lists`: the
two origin-curve domains C2 needs. `candidate_curves_walker` states the timestamps against the actual walker states
at T_j and T_{j+1}; `candidate_curves_exists_fuel` gives sufficient public fuel; `candidate_curves_observation`
instantiates the domain list with the completed exploration's positives; `candidate_curves_criterion` plugs the two
lists into C2, with the record, the oracle, its correctness, realisation and the visited-set and Π-domain
presentations as THEOREM HYPOTHESES only.

No external oracle question is asked and no stored-record field is read by any construction here; physical
realisation is not inferred for arbitrary finite tables — for these blank returns it is the reviewed bridge. The
visited-set list and the Π-domain list of C2 remain assumed presentations; companions are not enumerated, Π is not
constructed, and C2 is not operationally applied.
-/

namespace TurmiteLean.Parity

/-- **The two origin curves of a generated candidate**: for a snapshot in the blank replay's candidate list and a
complete pipeline run on its symbol table, there is an odd return index j (derived, not supplied) with the candidate
time T_j such that the first trace describes Γ_j, the lap table decodes to the stage j + 1, the second trace
describes Γ_{j+1}, and the two count-one lists are the exact count-one domains of C2. -/
theorem candidate_curves (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (hp : tablePipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      DescribesOrigin (lapIter j blank) r₁ ∧
      tableSymbols F₁ = lapIter (j + 1) blank ∧
      DescribesOrigin (lapIter (j + 1) blank) r₂ ∧
      (∀ x : Cell, visitCount (lapIter j blank) x = 1 ↔ x ∈ traceCountOne r₁) ∧
      (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ traceCountOne r₂) := by
  obtain ⟨j, hj, ht, _, hsym, _, _⟩ := blankReplay_candidate_sound_general D₀ c hc
  have hσ : tableSymbols (tableOfSnapshot c.2) = lapIter j blank := by
    rw [tableOfSnapshot_symbols, hsym, W_returnTime_symbols blank blank_blockAligned j]
  obtain ⟨hd₁, hF₁, hd₂⟩ := tablePipeline_complete_spec _ fuel r₁ F₁ r₂ hp
  rw [hσ, ← lapIter_succ' j blank] at hF₁ hd₂
  rw [hσ] at hd₁
  exact ⟨j, hj, ht, hd₁, hF₁, hd₂, fun x => (hd₁.countOne x).symm, fun x => (hd₂.countOne x).symm⟩

/-- **The timestamps against the actual walker**: the first trace describes Γ of the walker's symbols at T_j, the
lap table decodes to the walker's symbols at T_{j+1}, and the second trace describes Γ of those (the reviewed
`W_returnTime_symbols` at j and j + 1). -/
theorem candidate_curves_walker (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (hp : tablePipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      DescribesOrigin (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols r₁ ∧
      tableSymbols F₁ = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (j + 1))).symbols ∧
      DescribesOrigin (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (j + 1))).symbols r₂ := by
  obtain ⟨j, hj, ht, hd₁, hF₁, hd₂, _, _⟩ := candidate_curves D₀ c hc fuel r₁ F₁ r₂ hp
  refine ⟨j, hj, ht, ?_, ?_, ?_⟩
  · rw [W_returnTime_symbols blank blank_blockAligned j]
    exact hd₁
  · rw [W_returnTime_symbols blank blank_blockAligned (j + 1)]
    exact hF₁
  · rw [W_returnTime_symbols blank blank_blockAligned (j + 1)]
    exact hd₂

/-- **Sufficient public fuel for a candidate**: beyond some fuel the pipeline on the snapshot's table completes,
and every such run describes Γ_j and Γ_{j+1} of the derived odd index j. -/
theorem candidate_curves_exists_fuel (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ r₁ F₁ r₂, tablePipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ ∧
      ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
        DescribesOrigin (lapIter j blank) r₁ ∧ tableSymbols F₁ = lapIter (j + 1) blank ∧
        DescribesOrigin (lapIter (j + 1) blank) r₂ := by
  obtain ⟨N, hN⟩ := tablePipeline_exists_fuel (tableOfSnapshot c.2)
  refine ⟨N, fun fuel hf => ?_⟩
  obtain ⟨r₁, F₁, r₂, hp⟩ := hN fuel hf
  obtain ⟨j, hj, ht, hd₁, hF₁, hd₂, _, _⟩ := candidate_curves D₀ c hc fuel r₁ F₁ r₂ hp
  exact ⟨r₁, F₁, r₂, hp, j, hj, ht, hd₁, hF₁, hd₂⟩

/-- **The same over a completed exploration's positive list**: `R`, `ov` and `fuel₀` only name the domain list
`(exploration R ov fuel₀).positives`; no record field is read and no question is asked. -/
theorem candidate_curves_observation (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat)
    (c : Nat × BlankReplayState (dedupCells (exploration R ov fuel₀).positives))
    (hc : c ∈ (blankReplay (exploration R ov fuel₀).positives).candidates) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (hp : tablePipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      DescribesOrigin (lapIter j blank) r₁ ∧
      tableSymbols F₁ = lapIter (j + 1) blank ∧
      DescribesOrigin (lapIter (j + 1) blank) r₂ ∧
      (∀ x : Cell, visitCount (lapIter j blank) x = 1 ↔ x ∈ traceCountOne r₁) ∧
      (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ traceCountOne r₂) :=
  candidate_curves _ c hc fuel r₁ F₁ r₂ hp

/-- **The C2 plug**: for the derived index j, under the hypotheses of the reviewed L7″ and exact presentations of the
visited set and of the Π-domain (theorem hypotheses), candidate realisation with oracle correctness at j is the list
comparison over the two computed count-one lists. -/
theorem candidate_curves_criterion (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (hp : tablePipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      ∀ (i : Nat) (R : StoredArcState) (o : {u : Cell // ¬ R.Material u} → Rotor),
        RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o →
        visitedIter j blank emptyVisited = visitedIter i blank emptyVisited →
        ∀ (L LPi : List Cell), (∀ x : Cell, visitedIter i blank emptyVisited x = true ↔ x ∈ L) →
          (∀ x : Cell, (observeArcs blank j).erase.PiDom x ↔ x ∈ LPi) →
          ((RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o) ↔
            CriterionLists R o j L (traceCountOne r₁) (traceCountOne r₂) LPi) := by
  obtain ⟨j, hj, ht, _, _, _, h1, h2⟩ := candidate_curves D₀ c hc fuel r₁ F₁ r₂ hp
  exact ⟨j, hj, ht, fun i R o hR ho hV L LPi hL hLPi =>
    candidateCriterion_lists i j R o hR ho hV L (traceCountOne r₁) (traceCountOne r₂) LPi hL h1 h2 hLPi⟩

end TurmiteLean.Parity
