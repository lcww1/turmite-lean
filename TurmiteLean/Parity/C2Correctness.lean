import TurmiteLean.Parity.C2Compare
import TurmiteLean.Parity.TableCandidateFossils
import TurmiteLean.Parity.CriterionObservation

/-!
# The C2 comparison, part 4: exact candidate compatibility

Item 5 of the m6-c2-comparison commission.

The input is authentic at the blank return i (`RealisesArcs R blank i`, with correct original-domain rotor and
visitedness oracles at i); the reviewed observer has completed (`(exploration R ov fuel₀).queue = []`); `c` is a
candidate of the reviewed blank replay on the observation's positive list E, and its fossil pipeline has completed.
The candidate's odd return index j is DERIVED (`candidate_fossils`, together with the symbols conjunct of the reviewed
replay soundness, identified by `returnTime_inj`: `candidate_fossils_symbols`), with its visited-set presentation and
the equality with the input's visited set (`visitedIter_eq_of_positives`).

* `c2_comparisons_iff` (and its projections `c2_rotors_iff`, `c2_f0_iff`, `c2_f1_iff`, `c2_pi_iff`), `c2_evidence_iff`:
  each Boolean of the core is exactly the matching clause of the reviewed `candidateCriterion_of_observation` at the
  derived j: F0 and π against the ORIGINAL table (stage j), F1 against the computed LAP table (stage j + 1), the
  captured rotor values against T_j. No authenticity hypothesis is needed for these.
* `c2_criterionLists_iff`: acceptance by the core is exactly the reviewed list proposition `CriterionLists` over E, the
  two computed count-one lists and the generated Π list, with R's own Π-domain guard; no Π-domain identification is
  used or assumed, and none is needed, for any record R.
* `c2_piDom_identification`: under authenticity, once the three PRECEDING comparisons (rotors, F0, F1) pass, the
  generated Π list is exactly R's Π-domain: derived through the reviewed C2 proof (`criterion_piDom_iff_record`),
  never assumed.
* `c2_accepted_iff`, `c2_rejected_iff`, `c2_compatibility`: for completed candidate geometry, acceptance by the public
  wrapper is equivalent to the full compatibility package at j (`RealisesArcs R blank j`, rotor-oracle correctness and
  visitedness-oracle correctness at j on R's original domains) and rejection to its negation, both directions, one j,
  through `candidate_fossils_criterion` and the reviewed observation correspondence (`rotors_comparison_iff`,
  `visitedIter_eq_of_positives`, `visOracleCorrect_of_visited_eq`).

These theorems are CONDITIONAL ON INPUT AUTHENTICITY (`RealisesArcs R blank i`, `RotorOracleCorrect … i R o`,
`VisOracleCorrect … i R.erase ov`); the checker is NOT an authenticity test for arbitrary R: for an inauthentic record
`c2Compare` still returns an outcome, about which nothing is claimed here. Candidate realisation, full rotor equality,
Π-domain equality and compatibility are never assumed. The indices i and j appear in theorem statements only, never
as inputs of an operational definition.

Scope. The adopted M2 construction is continued within its recorded scope. M1 is used only in its established sense
of individual pointwise stored-field or domain reads: the decisions `R.F0 x`, `R.F1 x` and `R.erase.PiDom x`, and the
guarded read `R.π ⟨x, h⟩` inside that domain, all inside `c2ReadsOf`. This remains a mathematical operational model
until U1 is resolved: the public R-dependent wrapper is not claimed executable merely because its list processing is
computable. Everything is symbolic: no trajectory or concrete candidate is evaluated, and no synthetic witness, Golly
run, extraction or validation rerun is involved. The comparison adds no external question and regenerates no
transcript. The correctness theorems are conditional on input authenticity; the checker is not an authenticity test
for arbitrary R. Not done here: no fold of the checker over the candidate population, no candidate labels, no Λ, no
procedure P, no achievement (c), no determination or non-determination claim on R, no parity recovery, no residual
elimination, no Addendum 4, no `arcsAtt` integration and no complete stored-record construction.
-/

namespace TurmiteLean.Parity

/-! ## The derived index and the decoded symbols -/

/-- **The candidate's decoded table is the stage j field** for the odd index j of its time (the symbols conjunct of
the reviewed `blankReplay_candidate_sound_general` with `W_returnTime_symbols`). -/
theorem candidate_table_symbols (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      tableSymbols (tableOfSnapshot c.2) = lapIter j blank := by
  obtain ⟨j, hj, ht, _, hsym, _, _⟩ := blankReplay_candidate_sound_general D₀ c hc
  exact ⟨j, hj, ht, by rw [tableOfSnapshot_symbols, hsym, W_returnTime_symbols blank blank_blockAligned j]⟩

/-- **The fossil domains with the symbols equation, for ONE derived j**: the conjuncts of the reviewed
`candidate_fossils` together with `tableSymbols (tableOfSnapshot c.2) = lapIter j blank`, the two witnesses
identified by `returnTime_inj` from their two candidate-time equations. -/
theorem candidate_fossils_symbols (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      tableSymbols (tableOfSnapshot c.2) = lapIter j blank ∧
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
  obtain ⟨j, hj, ht, hd₁, hF₁, hd₂, h1, h2, ha1, ha2, hcells, hpi, hnd, hvis⟩ :=
    candidate_fossils D₀ c hc fuel r₁ F₁ r₂ sites rs pi hp
  obtain ⟨j', _, ht', hσ⟩ := candidate_table_symbols D₀ c hc
  have e : j' = j := returnTime_inj blank blank_blockAligned.finiteRotorSupport (ht'.symm.trans ht)
  subst e
  exact ⟨j', hj, ht, hσ, hd₁, hF₁, hd₂, h1, h2, ha1, ha2, hcells, hpi, hnd, hvis⟩

/-- **The computed exchange decisions** of a complete fossil run: the decision of the ORIGINAL table on its trace is
`Exchanged` of its decoded field, and the decision of the computed LAP table on the second trace is `Exchanged` of the
lap table's decoded field (the reviewed `tableExchanged_iff` on the two closed origin traces). -/
theorem c2_exchange_decisions (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) :
    (∀ x : Cell, tableExchanged F r₁ x = true ↔ Exchanged (tableSymbols F) x) ∧
      (∀ x : Cell, tableExchanged F₁ r₂ x = true ↔ Exchanged (tableSymbols F₁) x) := by
  obtain ⟨hpp, _⟩ := tableFossilPipeline_complete_components F fuel r₁ F₁ r₂ sites rs pi hp
  obtain ⟨hc₁, rfl, _, rfl, hc₂⟩ := tablePipeline_complete_components F fuel r₁ F₁ r₂ hpp
  exact ⟨tableExchanged_iff F fuel hc₁, tableExchanged_iff F₁ fuel hc₂⟩

/-! ## Each comparison is its reviewed clause (no authenticity needed) -/

/-- **The four comparisons as the four clauses of `candidateCriterion_of_observation`**, for ONE derived j: the rotor
comparison over any captured rotor list against T_j; F0 against stage j on the record's own reads (ORIGINAL table);
F1 against stage j + 1 (computed LAP table); the guarded π comparison against T_j at the cells of the candidate's
Π-domain, with R's own guard. -/
theorem c2_comparisons_iff (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (R : StoredArcState) (rotors : List (Cell × Rotor)) (fuel : Nat)
    (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side))
    (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (c2RotorsOk (tableOfSnapshot c.2) rotors = true ↔ ∀ p ∈ rotors, p.2 = rotorOf (lapIter j blank p.1)) ∧
      (c2F0Ok (c2ReadsOf R) (tableOfSnapshot c.2) r₁ = true ↔
        ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) ∧
      (c2F1Ok (c2ReadsOf R) F₁ r₂ = true ↔
        ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 → (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) ∧
      (c2PiOk (c2ReadsOf R) (tableOfSnapshot c.2) pi = true ↔
        ∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
          R.π ⟨x, hx⟩ = parity (lapIter j blank x)) := by
  obtain ⟨j, hj, ht, hσ, _, hF₁, _, h1, h2, _, _, _, hpi, _, _⟩ :=
    candidate_fossils_symbols D₀ c hc fuel r₁ F₁ r₂ sites rs pi hp
  obtain ⟨hx₁, hx₂⟩ := c2_exchange_decisions _ fuel r₁ F₁ r₂ sites rs pi hp
  refine ⟨j, hj, ht, ?_, ?_, ?_, ?_⟩
  · rw [c2RotorsOk_iff, hσ]
  · rw [c2F0Ok_readsOf_iff]
    constructor
    · intro h x hx
      rw [← hσ, ← hx₁ x]
      exact h x ((h1 x).mp hx)
    · intro h x hx
      rw [hx₁ x, hσ]
      exact h x ((h1 x).mpr hx)
  · rw [c2F1Ok_readsOf_iff]
    constructor
    · intro h x hx
      rw [← hF₁, ← hx₂ x]
      exact h x ((h2 x).mp hx)
    · intro h x hx
      rw [hx₂ x, hF₁]
      exact h x ((h2 x).mpr hx)
  · rw [c2PiOk_readsOf_iff, hσ]
    exact ⟨fun h x hx hd => h x ((hpi x).mp hx) hd, fun h x hx hd => h x ((hpi x).mpr hx) hd⟩

/-- The rotor comparison over captured values is the rotor clause at T_j (no fuel, record or oracle involved). -/
theorem c2_rotors_iff (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (rotors : List (Cell × Rotor)) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (c2RotorsOk (tableOfSnapshot c.2) rotors = true ↔ ∀ p ∈ rotors, p.2 = rotorOf (lapIter j blank p.1)) := by
  obtain ⟨j, hj, ht, hσ⟩ := candidate_table_symbols D₀ c hc
  exact ⟨j, hj, ht, by rw [c2RotorsOk_iff, hσ]⟩

/-- The F0 comparison is the F0 clause at stage j (the ORIGINAL table). -/
theorem c2_f0_iff (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (R : StoredArcState) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (c2F0Ok (c2ReadsOf R) (tableOfSnapshot c.2) r₁ = true ↔
        ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) := by
  obtain ⟨j, hj, ht, _, h0, _, _⟩ := c2_comparisons_iff D₀ c hc R [] fuel r₁ F₁ r₂ sites rs pi hp
  exact ⟨j, hj, ht, h0⟩

/-- The F1 comparison is the F1 clause at stage j + 1 (the computed LAP table). -/
theorem c2_f1_iff (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (R : StoredArcState) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (c2F1Ok (c2ReadsOf R) F₁ r₂ = true ↔
        ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 → (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) := by
  obtain ⟨j, hj, ht, _, _, h1, _⟩ := c2_comparisons_iff D₀ c hc R [] fuel r₁ F₁ r₂ sites rs pi hp
  exact ⟨j, hj, ht, h1⟩

/-- The guarded π comparison is the π clause at T_j (the ORIGINAL table) on the candidate's Π-domain, with R's own
guard; the domain identification is neither used nor assumed. -/
theorem c2_pi_iff (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (R : StoredArcState) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (c2PiOk (c2ReadsOf R) (tableOfSnapshot c.2) pi = true ↔
        ∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
          R.π ⟨x, hx⟩ = parity (lapIter j blank x)) := by
  obtain ⟨j, hj, ht, _, _, _, h2⟩ := c2_comparisons_iff D₀ c hc R [] fuel r₁ F₁ r₂ sites rs pi hp
  exact ⟨j, hj, ht, h2⟩

/-- **The evidence**: acceptance by the core is exactly the right-hand side of the reviewed
`candidateCriterion_of_observation` at the derived j, for any captured rotor list. -/
theorem c2_evidence_iff (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) (R : StoredArcState) (rotors : List (Cell × Rotor)) (fuel : Nat)
    (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side))
    (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      ((c2Core (c2ReadsOf R) rotors (tableOfSnapshot c.2) r₁ F₁ r₂ pi).accepted = true ↔
        ((∀ p ∈ rotors, p.2 = rotorOf (lapIter j blank p.1)) ∧
          (∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) ∧
          (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
            (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) ∧
          (∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
            R.π ⟨x, hx⟩ = parity (lapIter j blank x)))) := by
  obtain ⟨j, hj, ht, hr, h0, h1, h2⟩ := c2_comparisons_iff D₀ c hc R rotors fuel r₁ F₁ r₂ sites rs pi hp
  exact ⟨j, hj, ht, by rw [c2Core_accepted_iff, hr, h0, h1, h2]⟩

/-- **Acceptance by the core is the reviewed list proposition** `CriterionLists` over E, the two computed count-one
lists and the generated Π list, for ANY record R (no authenticity hypothesis): the rotor comparison over the CAPTURED
values is the rotor-lookup comparison on E (`rotors_comparison_iff`), the F0 and F1 comparisons are the list clauses
through the computed exchange decisions, and the guarded π comparison is the reviewed clause itself, with R's own
guard; no Π-domain identification is used. -/
theorem c2_criterionLists_iff (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (hc : (exploration R ov fuel₀).queue = [])
    (c : Nat × BlankReplayState (dedupCells (exploration R ov fuel₀).positives))
    (hcm : c ∈ (blankReplay (exploration R ov fuel₀).positives).candidates) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      ((c2Core (c2ReadsOf R) (observation R o ov fuel₀).rotors (tableOfSnapshot c.2) r₁ F₁ r₂ pi).accepted = true ↔
        CriterionLists R o j (exploration R ov fuel₀).positives (traceCountOne r₁) (traceCountOne r₂) pi) := by
  obtain ⟨j, hj, ht, hσ, _, hF₁, _, _, _, _, _, _, _, _, _⟩ :=
    candidate_fossils_symbols _ c hcm fuel r₁ F₁ r₂ sites rs pi hp
  obtain ⟨hx₁, hx₂⟩ := c2_exchange_decisions _ fuel r₁ F₁ r₂ sites rs pi hp
  refine ⟨j, hj, ht, ?_⟩
  have hrot : c2RotorsOk (tableOfSnapshot c.2) (observation R o ov fuel₀).rotors = true ↔
      ∀ x ∈ (exploration R ov fuel₀).positives, R.rotorLookup o x = rotorOf (lapIter j blank x) := by
    rw [c2RotorsOk_iff, hσ]
    exact rotors_comparison_iff j R o ov fuel₀ hc
  have hf0 : c2F0Ok (c2ReadsOf R) (tableOfSnapshot c.2) r₁ = true ↔
      ∀ x ∈ traceCountOne r₁, (R.F0 x ↔ Exchanged (lapIter j blank) x) := by
    rw [c2F0Ok_readsOf_iff]
    constructor
    · intro h x hx
      rw [← hσ, ← hx₁ x]
      exact h x hx
    · intro h x hx
      rw [hx₁ x, hσ]
      exact h x hx
  have hf1 : c2F1Ok (c2ReadsOf R) F₁ r₂ = true ↔
      ∀ x ∈ traceCountOne r₂, (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x) := by
    rw [c2F1Ok_readsOf_iff]
    constructor
    · intro h x hx
      rw [← hF₁, ← hx₂ x]
      exact h x hx
    · intro h x hx
      rw [hx₂ x, hF₁]
      exact h x hx
  have hpi : c2PiOk (c2ReadsOf R) (tableOfSnapshot c.2) pi = true ↔
      ∀ x ∈ pi, ∀ hx : R.erase.PiDom x, R.π ⟨x, hx⟩ = parity (lapIter j blank x) := by
    rw [c2PiOk_readsOf_iff, hσ]
  rw [c2Core_accepted_iff, hrot, hf0, hf1, hpi]
  exact Iff.rfl

/-- **The Π-domain identification, derived through the reviewed C2 proof and the preceding comparisons**: for an
authentic input, once the rotor, F0 and F1 comparisons pass, the generated Π list is exactly R's Π-domain (the
candidate's Π presentation from `candidate_fossils` composed with the reviewed `criterion_piDom_iff_record`). The
guarded π test is not changed by it and never assumes it. -/
theorem c2_piDom_identification (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel₀).queue = [])
    (c : Nat × BlankReplayState (dedupCells (exploration R ov fuel₀).positives))
    (hcm : c ∈ (blankReplay (exploration R ov fuel₀).positives).candidates) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (c2RotorsOk (tableOfSnapshot c.2) (observation R o ov fuel₀).rotors = true →
        c2F0Ok (c2ReadsOf R) (tableOfSnapshot c.2) r₁ = true → c2F1Ok (c2ReadsOf R) F₁ r₂ = true →
        ∀ x : Cell, x ∈ pi ↔ R.erase.PiDom x) := by
  obtain ⟨j, hj, ht, hrot, hf0, hf1, _⟩ :=
    c2_comparisons_iff _ c hcm R (observation R o ov fuel₀).rotors fuel r₁ F₁ r₂ sites rs pi hp
  obtain ⟨j', _, ht', _, _, _, _, _, _, _, _, _, hpi, _, hE⟩ :=
    candidate_fossils_symbols _ c hcm fuel r₁ F₁ r₂ sites rs pi hp
  have e : j' = j := returnTime_inj blank blank_blockAligned.finiteRotorSupport (ht'.symm.trans ht)
  subst e
  refine ⟨j', hj, ht, fun h0 h1 h2 x => ?_⟩
  have hV := visitedIter_eq_of_positives i j' R ov fuel₀ hR hov hc hE
  have hr := (rotors_comparison_iff_visited i j' R o ov fuel₀ hR hov hc).mp (hrot.mp h0)
  exact (hpi x).symm.trans (criterion_piDom_iff_record i j' R o hR ho hV hr (hf0.mp h1) (hf1.mp h2) x)

/-! ## Exact candidate compatibility -/

/-- **Acceptance is the full compatibility package** (both directions). For an authentic input at the blank return
i with correct original-domain oracles, a completed observation, a candidate of the reviewed blank replay on its
positive list E and completed candidate geometry: there is an odd j (DERIVED) with the candidate time T_j, the
candidate's visited set exactly E and equal to the input's, such that the public wrapper ACCEPTS exactly when
`RealisesArcs R blank j`, the rotor oracle is correct at j and the visitedness oracle is correct at j, on R's original
domains. Conditional on input authenticity; not an authenticity test for arbitrary R. -/
theorem c2_accepted_iff (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel₀).queue = [])
    (c : Nat × BlankReplayState (dedupCells (exploration R ov fuel₀).positives))
    (hcm : c ∈ (blankReplay (exploration R ov fuel₀).positives).candidates) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (∀ x : Cell, visitedIter j blank emptyVisited x = true ↔ x ∈ (exploration R ov fuel₀).positives) ∧
      visitedIter j blank emptyVisited = visitedIter i blank emptyVisited ∧
      ((c2Observe R o ov fuel₀ (tableOfSnapshot c.2) fuel).IsAccepted ↔
        (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
          VisOracleCorrect blank blank_blockAligned j R.erase ov)) := by
  obtain ⟨j, hj, ht, hcl⟩ := c2_criterionLists_iff R o ov fuel₀ hc c hcm fuel r₁ F₁ r₂ sites rs pi hp
  obtain ⟨j₁, _, ht₁, _, _, _, _, _, _, _, _, _, _, _, hE⟩ :=
    candidate_fossils_symbols _ c hcm fuel r₁ F₁ r₂ sites rs pi hp
  have e₁ : j₁ = j := returnTime_inj blank blank_blockAligned.finiteRotorSupport (ht₁.symm.trans ht)
  subst e₁
  obtain ⟨j₂, _, ht₂, hcrit⟩ := candidate_fossils_criterion _ c hcm fuel r₁ F₁ r₂ sites rs pi hp
  have e₂ : j₂ = j₁ := returnTime_inj blank blank_blockAligned.finiteRotorSupport (ht₂.symm.trans ht)
  subst e₂
  have hV := visitedIter_eq_of_positives i j₂ R ov fuel₀ hR hov hc hE
  refine ⟨j₂, hj, ht, hE, hV, ?_⟩
  rw [c2Observe_isAccepted_iff R o ov fuel₀ hc _ fuel r₁ F₁ r₂ sites rs pi hp, hcl, ← hcrit i R o hR ho hV]
  exact ⟨fun h => ⟨h.1, h.2, visOracleCorrect_of_visited_eq i j₂ R ov hov hV⟩, fun h => ⟨h.1, h.2.1⟩⟩

/-- **Rejection is the negation of the full compatibility package**, under the same hypotheses and for the same
derived j (the comparison of a completed observation with completed geometry is definitive and exclusive).
Conditional on input authenticity; not an authenticity test for arbitrary R. -/
theorem c2_rejected_iff (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel₀).queue = [])
    (c : Nat × BlankReplayState (dedupCells (exploration R ov fuel₀).positives))
    (hcm : c ∈ (blankReplay (exploration R ov fuel₀).positives).candidates) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (∀ x : Cell, visitedIter j blank emptyVisited x = true ↔ x ∈ (exploration R ov fuel₀).positives) ∧
      visitedIter j blank emptyVisited = visitedIter i blank emptyVisited ∧
      ((c2Observe R o ov fuel₀ (tableOfSnapshot c.2) fuel).IsRejected ↔
        ¬ (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
          VisOracleCorrect blank blank_blockAligned j R.erase ov)) := by
  obtain ⟨j, hj, ht, hE, hV, hacc⟩ := c2_accepted_iff i R o ov fuel₀ hR ho hov hc c hcm fuel r₁ F₁ r₂ sites rs pi hp
  refine ⟨j, hj, ht, hE, hV, ?_⟩
  rw [c2Observe_isRejected_iff R o ov fuel₀ hc _ fuel r₁ F₁ r₂ sites rs pi hp, ← Bool.not_eq_true,
    ← c2Observe_isAccepted_iff R o ov fuel₀ hc _ fuel r₁ F₁ r₂ sites rs pi hp, hacc]

/-- **Exact candidate compatibility, packaged** (one derived j): the odd index, the candidate time, the visited-set
presentation and its equality with the input's, acceptance ⇔ the full compatibility package, rejection ⇔ its
negation, and definiteness. Conditional on input authenticity; the checker is not an authenticity test for arbitrary
R. -/
theorem c2_compatibility (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel₀).queue = [])
    (c : Nat × BlankReplayState (dedupCells (exploration R ov fuel₀).positives))
    (hcm : c ∈ (blankReplay (exploration R ov fuel₀).positives).candidates) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (∀ x : Cell, visitedIter j blank emptyVisited x = true ↔ x ∈ (exploration R ov fuel₀).positives) ∧
      visitedIter j blank emptyVisited = visitedIter i blank emptyVisited ∧
      ((c2Observe R o ov fuel₀ (tableOfSnapshot c.2) fuel).IsAccepted ↔
        (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
          VisOracleCorrect blank blank_blockAligned j R.erase ov)) ∧
      ((c2Observe R o ov fuel₀ (tableOfSnapshot c.2) fuel).IsRejected ↔
        ¬ (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
          VisOracleCorrect blank blank_blockAligned j R.erase ov)) ∧
      ((c2Observe R o ov fuel₀ (tableOfSnapshot c.2) fuel).IsAccepted ∨
        (c2Observe R o ov fuel₀ (tableOfSnapshot c.2) fuel).IsRejected) := by
  obtain ⟨j, hj, ht, hE, hV, hacc⟩ := c2_accepted_iff i R o ov fuel₀ hR ho hov hc c hcm fuel r₁ F₁ r₂ sites rs pi hp
  obtain ⟨j', _, ht', _, _, hrej⟩ := c2_rejected_iff i R o ov fuel₀ hR ho hov hc c hcm fuel r₁ F₁ r₂ sites rs pi hp
  have e : j' = j := returnTime_inj blank blank_blockAligned.finiteRotorSupport (ht'.symm.trans ht)
  subst e
  exact ⟨j', hj, ht, hE, hV, hacc, hrej, c2Observe_definitive R o ov fuel₀ hc _ fuel r₁ F₁ r₂ sites rs pi hp⟩

end TurmiteLean.Parity
