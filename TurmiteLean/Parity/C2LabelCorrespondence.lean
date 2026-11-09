import TurmiteLean.Parity.C2LabelHistory

/-!
# C2 labels, part 3: exact correspondence with Λ, stability and eventual exactness

Item 4 and the stability half of item 5 of the m6-c2-labels commission.

* `c2Survey_stable`: a ready public population is unchanged by larger public fuel, DERIVED from the reviewed
  observation stability (`c2Survey_observation_stable`: the captured observation, hence the candidate list, is that of
  the smaller fuel) and the reviewed population stability (`c2Population_stable`); the candidate list is never assumed
  to stay fixed. `c2LabelSurvey_stable` lifts it to the readout.
* `c2LabelSurvey_hasLabel_iff`: at an input authentic at the blank return i (`RealisesArcs R blank i`, with both
  original-domain oracles correct at i) and whenever the public population is ready, v is a label of the completed
  readout exactly when `blankLabelSet R o ov e v` holds, for the UNCHANGED Λ of `BoundedLabels.lean`; both directions
  are proved. Soundness starts from a contributing accepted receipt (`c2Survey_contribution_history`); completeness
  starts from ANY witness of Λ, however late, and obtains an accepted representative through the reviewed
  `c2Survey_covers_compatible`, whose decoded label at e is the witness's crossing label. Λ is not restricted to
  generated return indices, the witness is not assumed to lie within the replay bound, and no certified alternative
  replaces an actual blank return. Observation completion is derived from readiness (`c2Survey_ready_complete`):
  there is no separate completion or geometry premise.
* `c2LabelSurvey_own`, `c2LabelSurvey_labels_ne_nil`: for an authentic ODD input (the oddness premise explicit) the
  completed result contains the input's own actual label and is not empty. Nothing is claimed for an even input or an
  arbitrary record, and a completed-empty result is not an authenticity test.
* `c2LabelSurvey_eventually`: at an authentic input, beyond some public fuel (an existential witness of the proof,
  from the reviewed `c2Survey_eventually_ready`) the public result is complete, constant and exactly Λ. The threshold
  is not an operational input, and nothing is claimed about its size, the input's return time or its index.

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

/-! ## Stability after readiness, under larger public fuel -/

/-- **A ready public population is unchanged by larger public fuel**: completion is derived from readiness, the
captured observation (hence the candidate list) is that of the smaller fuel by the reviewed observation stability,
and the population of that observation is stable by the reviewed population stability. -/
theorem c2Survey_stable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel fuel' : Nat) (hready : (c2Survey R o ov fuel).ready = true)
    (hle : fuel ≤ fuel') : c2Survey R o ov fuel' = c2Survey R o ov fuel := by
  have hc := c2Survey_ready_complete R o ov fuel hready
  rw [c2Survey_observation_stable R o ov fuel hc fuel' hle]
  exact c2Population_stable R (observation R o ov fuel) fuel fuel' hready hle

/-- **The readout is stable after readiness** under larger public fuel. -/
theorem c2LabelSurvey_stable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel fuel' : Nat)
    (hready : (c2Survey R o ov fuel).ready = true) (hle : fuel ≤ fuel') :
    c2LabelSurvey R o ov e fuel' = c2LabelSurvey R o ov e fuel :=
  congrArg (fun p => c2LabelReadout p e) (c2Survey_stable R o ov fuel fuel' hready hle)

/-- The completed form of the public readout under readiness. -/
theorem c2LabelSurvey_complete_of_ready (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat)
    (hready : (c2Survey R o ov fuel).ready = true) :
    c2LabelSurvey R o ov e fuel = .complete (c2Survey R o ov fuel) (c2Contributions (c2Survey R o ov fuel) e)
      (c2LabelSet (c2Contributions (c2Survey R o ov fuel) e)) :=
  c2LabelReadout_of_ready (c2Survey R o ov fuel) e hready

/-! ## Exact correspondence with Λ, both directions -/

/-- **The completed finite label set is exactly Λ.** At an input authentic at the blank return i, with both
original-domain oracles correct, whenever the public population is ready: v is a label of the completed readout iff
`blankLabelSet R o ov e v`. (→) a contributing accepted receipt gives a compatible odd return whose actual label is
v. (←) ANY witness j of Λ, however late, has an accepted representative (the reviewed `c2Survey_covers_compatible`)
whose decoded label at e is j's actual label, so v contributes. Λ is unchanged and unrestricted; completion is
derived from readiness. -/
theorem c2LabelSurvey_hasLabel_iff (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hready : (c2Survey R o ov fuel).ready = true)
    (v : Parity) : (c2LabelSurvey R o ov e fuel).HasLabel v ↔ blankLabelSet R o ov e v := by
  rw [c2LabelSurvey_complete_of_ready R o ov e fuel hready]
  show v ∈ c2LabelSet (c2Contributions (c2Survey R o ov fuel) e) ↔ _
  rw [mem_c2LabelSet]
  constructor
  · rintro ⟨n, hmem⟩
    exact c2Survey_contribution_history i R o ov e fuel hR ho hov hready n v hmem
  · rintro ⟨j, hj, hRj, hoj, hovj, hv⟩
    have hc := c2Survey_ready_complete R o ov fuel hready
    obtain ⟨n, h, hpos, _, _, _, _, _, _, _, _, _, hp⟩ :=
      c2Survey_covers_compatible i R o ov fuel hR ho hov hc hready j hj hRj hoj hovj
    have hn : n < (c2Survey R o ov fuel).outcomes.length := by
      rw [c2Survey_outcomes_length R o ov fuel hc]
      exact h
    have hacc : ((c2Survey R o ov fuel).outcomes[n]'hn).IsAccepted :=
      ((c2Population_mem_positions R (observation R o ov fuel) fuel n hn).1).mp hpos
    have hacc' : (c2Compare R (observation R o ov fuel)
        (tableOfSnapshot ((blankReplay (exploration R ov fuel).positives).candidates[n]'h).2) fuel).IsAccepted := by
      rw [← c2Survey_outcome_eq R o ov fuel hc n h]
      exact hacc
    refine ⟨n, (c2Survey_contributions_iff R o ov e fuel hc n v).mpr ⟨h, hacc', ?_⟩⟩
    rw [← hv]
    exact (parityOfBit_eq_of_val _ _ (hp e)).symm

/-- The Λ correspondence, stated on the completed readout's label list. -/
theorem c2LabelSurvey_labels_iff (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hready : (c2Survey R o ov fuel).ready = true) :
    ∃ cs ls, c2LabelSurvey R o ov e fuel = .complete (c2Survey R o ov fuel) cs ls ∧
      ∀ v, v ∈ ls ↔ blankLabelSet R o ov e v := by
  refine ⟨c2Contributions (c2Survey R o ov fuel) e, c2LabelSet (c2Contributions (c2Survey R o ov fuel) e),
    c2LabelSurvey_complete_of_ready R o ov e fuel hready, fun v => ?_⟩
  have h := c2LabelSurvey_hasLabel_iff i R o ov e fuel hR ho hov hready v
  rw [c2LabelSurvey_complete_of_ready R o ov e fuel hready] at h
  exact h

/-! ## The input's own label and nonemptiness, for an authentic odd input -/

/-- **The input's own actual label is output**, for an authentic ODD input (the oddness premise explicit). -/
theorem c2LabelSurvey_own (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hi : i % 2 = 1)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hready : (c2Survey R o ov fuel).ready = true) :
    (c2LabelSurvey R o ov e fuel).HasLabel (historyParity blank blank_blockAligned i e) :=
  (c2LabelSurvey_hasLabel_iff i R o ov e fuel hR ho hov hready _).mpr (blankLabelSet_own i R o ov e hi hR ho hov)

/-- **Nonemptiness for an authentic ODD input**: the completed label list is not empty. Nothing is claimed for an
even input or an arbitrary record, and a completed-empty result is not an authenticity test. -/
theorem c2LabelSurvey_labels_ne_nil (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hi : i % 2 = 1)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hready : (c2Survey R o ov fuel).ready = true) :
    ∃ cs ls, c2LabelSurvey R o ov e fuel = .complete (c2Survey R o ov fuel) cs ls ∧ ls ≠ [] := by
  obtain ⟨cs, ls, heq, hiff⟩ := c2LabelSurvey_labels_iff i R o ov e fuel hR ho hov hready
  exact ⟨cs, ls, heq, List.ne_nil_of_mem ((hiff _).mpr (blankLabelSet_own i R o ov e hi hR ho hov))⟩

/-! ## Eventual exactness -/

/-- **Eventually complete, stable and exactly Λ**: at an authentic input there is a public fuel N (an existential
witness of the proof, from the reviewed `c2Survey_eventually_ready`) beyond which the public readout is complete,
equal to its value at N, and its labels are exactly Λ. The public fuel is the budget parameter of a mathematical
operational model, not elementary execution time; nothing is claimed about the size of N. -/
theorem c2LabelSurvey_eventually (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) :
    ∃ N, ∀ fuel, N ≤ fuel → (c2LabelSurvey R o ov e fuel).IsComplete ∧
      c2LabelSurvey R o ov e fuel = c2LabelSurvey R o ov e N ∧
      ∀ v, (c2LabelSurvey R o ov e fuel).HasLabel v ↔ blankLabelSet R o ov e v := by
  obtain ⟨N, hN⟩ := c2Survey_eventually_ready i R o ov hR hov
  refine ⟨N, fun fuel hf => ⟨?_, ?_, fun v => c2LabelSurvey_hasLabel_iff i R o ov e fuel hR ho hov (hN fuel hf).1 v⟩⟩
  · exact (c2LabelReadout_isComplete_iff (c2Survey R o ov fuel) e).mpr (hN fuel hf).1
  · exact congrArg (fun p => c2LabelReadout p e) (hN fuel hf).2

end TurmiteLean.Parity
