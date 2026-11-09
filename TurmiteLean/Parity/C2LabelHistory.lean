import TurmiteLean.Parity.C2Labels

/-!
# C2 labels, part 2: the actual-history meaning of a snapshot label

Item 3 of the m6-c2-labels commission.

* `c2Candidate_label_history`: for EVERY generated candidate of the reviewed blank replay, on ANY domain list, one
  odd return index j is derived in the proof from the candidate's captured time (`c.1 = returnTime blank ⋯ j`), and
  at EVERY half-edge e the decoded label of the candidate's finite state equals the actual crossing label
  `historyParity blank blank_blockAligned j e`. No hypothesis places e or its cell in the visited presentation: the
  reviewed replay soundness and parity correspondence `blankReplay_candidate_sound_general` covers every half-edge
  (its proof runs through the reviewed `blankReplay_reconstruct`, whose proof is the decoder's three-case analysis).
* `c2Label_own_endpoint`, `c2Label_opposite_endpoint`, `c2Label_neither_endpoint`: the decoder's three cases for the
  converted label (the reviewed `blankReplayParity_of_mem`, `blankReplayParity_of_cross_mem` and
  `blankReplayParity_of_not_mem`); `c2Candidate_label_history_neither`: an edge with neither endpoint in the domain
  has actual crossing parity 0, the "0 otherwise" of the procedure's label step made exact.
* `c2Population_contributions_iff`, `c2Survey_contributions_iff`: on a completed observation the contributions at e
  are, position by position, the accepted candidates with their decoded labels.
* `c2Survey_receipt_label`, `c2Survey_position_label`: an accepted receipt (an accepted position) of the actual
  public population carries ONE odd return index j, identified by its captured time, with the full compatibility
  package at j (derived from acceptance through the reviewed `c2Survey_receipt_compatibility` and
  `c2Survey_position_compatibility` under the existing authenticity hypotheses) and the actual label at every
  half-edge. The index supplied by compatibility and the index supplied by the replay soundness are identified
  through the captured-time equations and `returnTime_inj`; their equality is never assumed.
* `c2Survey_ready_complete`: readiness gives the completed exploration, so no separate completion premise is needed;
  `c2Survey_contribution_history`: every contribution of a ready public population at an authentic input is the
  actual label of a compatible odd blank return.

No operational definition is introduced in this module: the indices and the semantic predicates occur in theorem
statements and proofs only, and the existing internal blank replay remains the sole trajectory construction.

Scope. The adopted M2 construction and the M1 reading (individual pointwise stored-field or domain reads, all inside
the reviewed boundary `c2ReadsOf`, reused unchanged) are continued within their recorded scope. U1 remains
unresolved: this is a mathematical operational model, not a claim of executable stored-record access. Everything is
symbolic: no concrete trajectory or candidate is evaluated, and no synthetic witness, Golly run, extraction,
empirical validation, push, amendment of earlier commits or Addendum 4 work is involved. The correctness theorems are
conditional on input authenticity: neither readiness nor a labelled result is an authenticity test, and a
completed-empty result is not one either. The public fuel is the observer's and the geometry's budget parameter of a
mathematical operational model, not elementary execution time: no practical running-time bound and no executable
implementation is claimed. `DeterminedByData` is neither proved nor refuted, and neither a singleton nor a two-label
occurrence on R is established. No achievement-(c) equivalence is claimed. Stop line: no execution of the procedure,
no universal determination or non-determination on R, no elimination of the transducer's residual inputs, no recovery
rule integrated into M6/M7, no resolution of U1, no empirical execution and no Addendum 4.
-/

namespace TurmiteLean.Parity

/-! ## The decoder's three cases, for the converted label -/

/-- **Own endpoint**: when the half-edge's own cell lies in the domain, the label is read from that cell's row (the
reviewed `blankReplayParity_of_mem`). -/
theorem c2Label_own_endpoint {D : List Cell} (st : BlankReplayState D) (e : LatticeHalfEdge) (h : e.cell ∈ D) :
    parityOfBit (blankReplayParity st e) = parityOfBit (st.parities ⟨e.cell, h⟩ e.side) :=
  congrArg parityOfBit (blankReplayParity_of_mem st e h)

/-- **Opposite endpoint**: when only the other endpoint lies in the domain, the label is read from its row, at the
representative `cross e` (the reviewed `blankReplayParity_of_cross_mem`). -/
theorem c2Label_opposite_endpoint {D : List Cell} (st : BlankReplayState D) (e : LatticeHalfEdge) (h : e.cell ∉ D)
    (h' : (cross e).cell ∈ D) :
    parityOfBit (blankReplayParity st e) = parityOfBit (st.parities ⟨(cross e).cell, h'⟩ (cross e).side) :=
  congrArg parityOfBit (blankReplayParity_of_cross_mem st e h h')

/-- **Neither endpoint**: the decoded label is 0 (the reviewed `blankReplayParity_of_not_mem`). -/
theorem c2Label_neither_endpoint {D : List Cell} (st : BlankReplayState D) (e : LatticeHalfEdge) (h : e.cell ∉ D)
    (h' : (cross e).cell ∉ D) : parityOfBit (blankReplayParity st e) = 0 :=
  congrArg parityOfBit (blankReplayParity_of_not_mem st e h h')

/-! ## A generated candidate's label is the actual history label, at every half-edge -/

/-- **The snapshot label's actual-history meaning**: for every generated candidate of the reviewed blank replay on
any domain list, one odd return index j is derived from the candidate's captured time, and at EVERY half-edge the
candidate's decoded label is the actual crossing label at T_j. There is no hypothesis on the half-edge (in
particular none placing its cell in the visited presentation): the reviewed `blankReplay_candidate_sound_general`
gives the parity correspondence at every half-edge, by the decoder's three cases inside the reviewed
`blankReplay_reconstruct`. -/
theorem c2Candidate_label_history (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      ∀ e : LatticeHalfEdge, parityOfBit (blankReplayParity c.2 e) = historyParity blank blank_blockAligned j e := by
  obtain ⟨j, hj, ht, _, _, _, hp⟩ := blankReplay_candidate_sound_general D₀ c hc
  exact ⟨j, hj, ht, fun e => parityOfBit_eq_of_val _ _ (hp e)⟩

/-- **The neither-endpoint reading made exact**: at a half-edge with neither endpoint in the domain, the actual
crossing label of the candidate's return is 0. -/
theorem c2Candidate_label_history_neither (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀))
    (hc : c ∈ (blankReplay D₀).candidates) :
    ∃ j : Nat, j % 2 = 1 ∧ c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      ∀ e : LatticeHalfEdge, e.cell ∉ dedupCells D₀ → (cross e).cell ∉ dedupCells D₀ →
        historyParity blank blank_blockAligned j e = 0 := by
  obtain ⟨j, hj, ht, hl⟩ := c2Candidate_label_history D₀ c hc
  exact ⟨j, hj, ht, fun e h h' => (hl e).symm.trans (c2Label_neither_endpoint c.2 e h h')⟩

/-! ## The contributions of a completed population, positionally -/

/-- On a completed observation the contributions at e are, position by position, the generated candidates whose
comparison is accepted, each with its decoded label. -/
theorem c2Population_contributions_iff (R : StoredArcState) (obs : Observation) (hc : obs.IsComplete) (fuel : Nat)
    (e : LatticeHalfEdge) (n : Nat) (v : Parity) :
    (n, v) ∈ c2Contributions (c2Population R obs fuel) e ↔
      ∃ h : n < (blankReplay obs.state.positives).candidates.length,
        (c2Compare R obs (tableOfSnapshot ((blankReplay obs.state.positives).candidates[n]'h).2) fuel).IsAccepted ∧
        v = parityOfBit (blankReplayParity ((blankReplay obs.state.positives).candidates[n]'h).2 e) := by
  cases obs with
  | exhausted s => exact False.elim hc
  | completed s rotors qs =>
    show (n, v) ∈ c2AcceptedLabels e 0 (c2Receipts R (.completed s rotors qs) fuel) ↔ _
    rw [mem_c2AcceptedLabels]
    constructor
    · rintro ⟨m, hm, hnm, hacc, hv⟩
      have hm' : m < (blankReplay (Observation.completed s rotors qs).state.positives).candidates.length := by
        rw [← c2Receipts_length R (.completed s rotors qs) fuel]
        exact hm
      have e1 : n = m := by omega
      subst e1
      have hr := c2Receipts_getElem R (.completed s rotors qs) fuel n hm'
      refine ⟨hm', ?_, ?_⟩
      · rw [hr] at hacc
        exact hacc
      · rw [hv, C2Receipt.label_eq, hr]
    · rintro ⟨h, hacc, hv⟩
      have hm : n < (c2Receipts R (.completed s rotors qs) fuel).length := by
        rw [c2Receipts_length]
        exact h
      have hr := c2Receipts_getElem R (.completed s rotors qs) fuel n h
      refine ⟨n, hm, (Nat.zero_add n).symm, ?_, ?_⟩
      · rw [hr]
        exact hacc
      · rw [C2Receipt.label_eq, hr]
        exact hv

/-- **The contributions of the public population, positionally**: on a completed exploration, (n, v) is a
contribution at e iff n is a position of the generated candidate list whose comparison against the captured
observation is accepted and whose decoded label at e is v. -/
theorem c2Survey_contributions_iff (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat)
    (hc : (exploration R ov fuel).queue = []) (n : Nat) (v : Parity) :
    (n, v) ∈ c2Contributions (c2Survey R o ov fuel) e ↔
      ∃ h : n < (blankReplay (exploration R ov fuel).positives).candidates.length,
        (c2Compare R (observation R o ov fuel)
          (tableOfSnapshot ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).2) fuel).IsAccepted ∧
        v = parityOfBit (blankReplayParity ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).2 e) := by
  have key := c2Population_contributions_iff R (observation R o ov fuel)
    ((observation_isComplete_iff R o ov fuel).mpr hc) fuel e n v
  rw [observation_positives_state R o ov fuel] at key
  exact key

/-! ## Readiness gives completion -/

/-- **Completion from readiness**: a ready public population has a completed exploration (the reviewed
`c2Population_ready_iff` and `observation_isComplete_iff`); no separate completion premise is needed. -/
theorem c2Survey_ready_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hready : (c2Survey R o ov fuel).ready = true) :
    (exploration R ov fuel).queue = [] :=
  (observation_isComplete_iff R o ov fuel).mp ((c2Population_ready_iff R (observation R o ov fuel) fuel).mp hready).1

/-! ## Accepted receipts and positions of the public population carry actual labels -/

/-- **An accepted receipt carries an actual label**: at an authentic input with a completed exploration, an accepted
receipt of the public population has ONE odd return index j, identified by its captured time, at which the full
compatibility package holds (derived from acceptance through the reviewed `c2Survey_receipt_compatibility`), and its
label at every half-edge is the actual crossing label at T_j. The index of the compatibility theorem and the index of
the replay soundness are identified through the captured-time equations and `returnTime_inj`. -/
theorem c2Survey_receipt_label (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (r : C2Receipt (observation R o ov fuel).state.positives) (hr : r ∈ c2Receipts R (observation R o ov fuel) fuel)
    (hacc : r.outcome.IsAccepted) :
    ∃ j : Nat, j % 2 = 1 ∧ r.candidate.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
      VisOracleCorrect blank blank_blockAligned j R.erase ov ∧
      ∀ e : LatticeHalfEdge, r.label e = historyParity blank blank_blockAligned j e := by
  obtain ⟨j₁, hj₁, ht₁, hiff, _⟩ := c2Survey_receipt_compatibility i R o ov fuel hR ho hov hc r hr (Or.inl hacc)
  obtain ⟨hRj, hoj, hovj⟩ := hiff.mp hacc
  obtain ⟨j₂, _, ht₂, hlab⟩ :=
    c2Candidate_label_history (observation R o ov fuel).state.positives r.candidate ((mem_c2Receipts R _ fuel r).mp hr).1
  have hj : j₁ = j₂ := returnTime_inj blank blank_blockAligned.finiteRotorSupport (ht₁.symm.trans ht₂)
  subst hj
  exact ⟨j₁, hj₁, ht₁, hRj, hoj, hovj, hlab⟩

/-- **An accepted position carries an actual label**: the accepted outcome at position n of the public population is
the comparison of the n-th generated candidate, whose captured time is T_j for ONE odd j with the full compatibility
package, and whose decoded label at every half-edge is the actual crossing label at T_j (the two indices identified
through `returnTime_inj`). -/
theorem c2Survey_position_label (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (n : Nat) (hn : n < (c2Survey R o ov fuel).outcomes.length)
    (hacc : ((c2Survey R o ov fuel).outcomes[n]'hn).IsAccepted) :
    ∃ h : n < (blankReplay (exploration R ov fuel).positives).candidates.length, ∃ j : Nat, j % 2 = 1 ∧
      ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).1 =
        returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
      VisOracleCorrect blank blank_blockAligned j R.erase ov ∧
      ∀ e : LatticeHalfEdge,
        parityOfBit (blankReplayParity ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).2 e) =
          historyParity blank blank_blockAligned j e := by
  obtain ⟨h, j₁, hj₁, ht₁, _, _, hiff, _⟩ :=
    c2Survey_position_compatibility i R o ov fuel hR ho hov hc n hn (Or.inl hacc)
  obtain ⟨hRj, hoj, hovj⟩ := hiff.mp hacc
  obtain ⟨j₂, _, ht₂, hlab⟩ := c2Candidate_label_history _ _ (List.getElem_mem h)
  have hj : j₁ = j₂ := returnTime_inj blank blank_blockAligned.finiteRotorSupport (ht₁.symm.trans ht₂)
  subst hj
  exact ⟨h, j₁, hj₁, ht₁, hRj, hoj, hovj, hlab⟩

/-- **Every contribution is an actual label** (the soundness core of the Λ correspondence): at an authentic input,
whenever the public population is ready, every contribution (n, v) at e comes from a contributing ACCEPTED RECEIPT of
the public population (its receipt at position n), whose compatible odd return j is derived from acceptance and whose
decoded label is identified with the actual crossing label at T_j (`c2Survey_receipt_label`); so v is the actual
label of a compatible odd blank return. Completion is derived from readiness. -/
theorem c2Survey_contribution_history (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hready : (c2Survey R o ov fuel).ready = true)
    (n : Nat) (v : Parity) (hmem : (n, v) ∈ c2Contributions (c2Survey R o ov fuel) e) :
    ∃ j : Nat, j % 2 = 1 ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
      VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ historyParity blank blank_blockAligned j e = v := by
  have hc := c2Survey_ready_complete R o ov fuel hready
  rw [c2Survey_of_complete R o ov fuel hc] at hmem
  obtain ⟨m, hm, _, hacc, hv⟩ := (mem_c2Contributions _ _ e n v).mp hmem
  obtain ⟨j, hj, _, hRj, hoj, hovj, hlab⟩ :=
    c2Survey_receipt_label i R o ov fuel hR ho hov hc _ (List.getElem_mem hm) hacc
  exact ⟨j, hj, hRj, hoj, hovj, (hlab e).symm.trans hv.symm⟩

end TurmiteLean.Parity
