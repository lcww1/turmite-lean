import TurmiteLean.Parity.C2SearchAccount

/-!
# C2 recovery, part 4: data-driven stopping and exactness of the search

Item 5 of the m6-c2-recovery commission.

**Eventual success as the public limit grows.** At an input authentic at the blank return i, with both
original-domain oracles correct, the bounded search eventually succeeds: beyond some search limit L it returns one
fixed completed result (`c2LabelSearch_eventually_found`, through the reviewed `c2LabelSurvey_eventually`). The
stopping fuel in that result is the one the SEARCH found (the least completed trial fuel,
`c2LabelSearch_found_least`); the existential witness of the reviewed theorem stays inside the proof and is neither
an operational input nor used to manufacture the returned stopping fuel.

**Exactness and stability of the captured result.** A completed search has a ready population at its stopping fuel
(`c2LabelSearch_found_ready`); its captured label set is exactly the UNCHANGED Λ, `blankLabelSet`
(`c2LabelSearch_found_exact`, through the reviewed `c2LabelSurvey_hasLabel_iff`); every larger trial fuel gives the
same reviewed readout (`c2LabelSearch_found_stable`); for an authentic ODD input the completed result is nonempty
(`c2LabelSearch_found_labels_ne_nil`) and, without a determination hypothesis, it is a singleton or the two-label
result (`c2LabelSearch_found_labels_cases`). The selector applied to the captured result is sound and stable without
any determination hypothesis (`c2LabelSearch_found_select_sound`, `c2LabelSearch_found_select_stable`).

**Under `DeterminedByData`.** The search eventually stops with the singleton containing the input's actual label
(`determinedByData_c2LabelSearch_eventually`), and the selector applied to that captured result returns the actual
label, stably at every larger fuel (`determinedByData_c2LabelSearch_selection`).

**What has been obtained.** An OBSERVABLE STOPPING PROCEDURE in the M1/M2 mathematical model: the stop is decided by
the captured readout's Boolean completion test and all stopping information comes from captured results. The trial
fuel, the search limit, the number of attempts and elementary execution time are four different quantities and none
is equated with another; no running-time bound is claimed and nothing is executable while U1 is open.

Scope. The adopted M2 construction and the M1 reading (individual pointwise stored-field or domain reads, all inside
the reviewed boundary `c2ReadsOf`, reused unchanged) are continued within their recorded scope; the established M1/M2
access contract is preserved and no new contract is introduced. U1 remains unresolved: this is a mathematical
operational model, not a claim of executable stored-record access, and resolving U1 is not needed to prove these
results in the existing mathematical access model. Everything is symbolic: no concrete trajectory or candidate is
evaluated, the search is not executed, and no synthetic witness, Golly run, extraction, empirical validation, push,
amendment of earlier commits or Addendum 4 work is involved. The correctness theorems are conditional on input
authenticity: `none` is not an authenticity rejection (it covers incompleteness, the completed-empty result and the
completed two-label result), and neither readiness nor a labelled result is an authenticity test. The trial fuel, the
search limit, the number of attempts and elementary execution time are four different quantities, none equated with
another: no running-time bound and no executable implementation is claimed. None of `DeterminedByData`,
`DeterminedByFiniteObservations` and `C2EventualRecovery` is proved true or false, and neither a singleton nor a
two-label occurrence on R is established; nothing here is an executable or elementary-step reading of achievement
(c). Stop line: no execution of the search, no universal determination or non-determination on R, no resolution of
U1, no selector integrated into M6/M7, no elimination of the transducer's residual inputs, no empirical execution and
no Addendum 4.
-/

namespace TurmiteLean.Parity

/-! ## Readiness at the stopping fuel -/

/-- **A completed search has a ready population at its stopping fuel** (the Boolean completion test of the captured
readout is the reviewed readiness gate). -/
theorem c2LabelSearch_found_ready (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) : (c2Survey R o ov f).ready = true :=
  (c2LabelReadout_isComplete_iff (c2Survey R o ov f) e).mp
    ((C2LabelReadout.isComplete_iff (c2LabelSurvey R o ov e f)).mp
      (c2LabelSearch_found_complete R o ov e limit atts f r h))

/-! ## Eventual success as the limit grows -/

/-- **The bounded search eventually succeeds as its public limit grows**: at an authentic input there are a limit L
and one completed result such that every limit at least L returns it. The witness of the reviewed
`c2LabelSurvey_eventually` is used inside the proof only: the stopping fuel f of the result is the one the search
itself found (`c2LabelSearch_found_of_complete`, then `c2LabelSearch_found_mono`). -/
theorem c2LabelSearch_eventually_found (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) :
    ∃ L atts f r, ∀ limit, L ≤ limit → c2LabelSearch R o ov e limit = .found atts f r := by
  obtain ⟨N, hN⟩ := c2LabelSurvey_eventually i R o ov e hR ho hov
  have hc : (c2LabelSurvey R o ov e N).isComplete = true :=
    (C2LabelReadout.isComplete_iff (c2LabelSurvey R o ov e N)).mpr (hN N (Nat.le_refl N)).1
  obtain ⟨atts, f, r, hfound, _⟩ := c2LabelSearch_found_of_complete R o ov e N N (Nat.le_refl N) hc
  exact ⟨N, atts, f, r, fun limit hl => c2LabelSearch_found_mono R o ov e N atts f r hfound limit hl⟩

/-! ## Exactness and stability of the captured result -/

/-- **The captured label set is exactly the unchanged Λ**: at an authentic input, v is a label of the captured
completed readout of the search iff `blankLabelSet R o ov e v`. -/
theorem c2LabelSearch_found_exact (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (atts : List C2SearchAttempt) (f : Nat)
    (r : C2LabelReadout) (h : c2LabelSearch R o ov e limit = .found atts f r) :
    ∀ v, r.HasLabel v ↔ blankLabelSet R o ov e v := by
  rw [c2LabelSearch_found_readout R o ov e limit atts f r h]
  exact c2LabelSurvey_hasLabel_iff i R o ov e f hR ho hov (c2LabelSearch_found_ready R o ov e limit atts f r h)

/-- **Every larger trial fuel gives the same reviewed readout** as the captured result (the reviewed stability, with
readiness at the stopping fuel). -/
theorem c2LabelSearch_found_stable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) (fuel' : Nat) (hle : f ≤ fuel') :
    c2LabelSurvey R o ov e fuel' = r :=
  (c2LabelSurvey_stable R o ov e f fuel' (c2LabelSearch_found_ready R o ov e limit atts f r h) hle).trans
    (c2LabelSearch_found_readout R o ov e limit atts f r h).symm

/-- **Nonemptiness for an authentic ODD input**: the captured completed result is the completed readout of the ready
population at the stopping fuel, with a nonempty label list. Without a determination hypothesis it may be a
singleton or the two-label result. -/
theorem c2LabelSearch_found_labels_ne_nil (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) (hi : i % 2 = 1)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (atts : List C2SearchAttempt) (f : Nat)
    (r : C2LabelReadout) (h : c2LabelSearch R o ov e limit = .found atts f r) :
    ∃ cs ls, r = .complete (c2Survey R o ov f) cs ls ∧ ls ≠ [] := by
  rw [c2LabelSearch_found_readout R o ov e limit atts f r h]
  exact c2LabelSurvey_labels_ne_nil i R o ov e f hi hR ho hov (c2LabelSearch_found_ready R o ov e limit atts f r h)

/-- **Singleton or two-label, without determination**: for an authentic ODD input the captured labels are `[0]`, `[1]`
or `[0, 1]` (never the completed-empty result); which one occurs is not decided here. -/
theorem c2LabelSearch_found_labels_cases (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) (hi : i % 2 = 1)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (atts : List C2SearchAttempt) (f : Nat)
    (r : C2LabelReadout) (h : c2LabelSearch R o ov e limit = .found atts f r) :
    r.labels = some [0] ∨ r.labels = some [1] ∨ r.labels = some [0, 1] := by
  obtain ⟨cs, ls, hr, hne⟩ := c2LabelSearch_found_labels_ne_nil i R o ov e limit hi hR ho hov atts f r h
  have hls : r.labels = some ls := by
    rw [hr]
    rfl
  have hset : ls = c2LabelSet (c2Contributions (c2Survey R o ov f) e) := by
    have h1 : (c2LabelSurvey R o ov e f).labels = some ls := by
      rw [← c2LabelSearch_found_readout R o ov e limit atts f r h]
      exact hls
    exact ((c2LabelReadout_labels_some_iff (c2Survey R o ov f) e ls).mp h1).2
  rw [hls]
  rcases c2LabelSet_cases (c2Contributions (c2Survey R o ov f) e) with h0 | h0 | h0 | h0
  · exact absurd (hset.trans h0) hne
  · exact Or.inl (congrArg some (hset.trans h0))
  · exact Or.inr (Or.inl (congrArg some (hset.trans h0)))
  · exact Or.inr (Or.inr (congrArg some (hset.trans h0)))

/-! ## The selector on the captured result, without determination -/

/-- **The selector applied to the captured result is sound without `DeterminedByData`**: at an authentic ODD input, a
value it selects is the input's actual crossing label at e. -/
theorem c2LabelSearch_found_select_sound (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) (hi : i % 2 = 1)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (atts : List C2SearchAttempt) (f : Nat)
    (r : C2LabelReadout) (h : c2LabelSearch R o ov e limit = .found atts f r) (v : Parity)
    (hv : r.selectSingleton = some v) : v = historyParity blank blank_blockAligned i e := by
  rw [c2LabelSearch_found_readout R o ov e limit atts f r h] at hv
  exact c2Recover_sound i R o ov e f hi hR ho hov v hv

/-- **The selector applied to the captured result is stable**: a value it selects is the answer of the recovery
composition at every fuel at least the stopping fuel. -/
theorem c2LabelSearch_found_select_stable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) (v : Parity) (hv : r.selectSingleton = some v) :
    ∀ fuel', f ≤ fuel' → (c2Recover R o ov e fuel').answer = some v := by
  rw [c2LabelSearch_found_readout R o ov e limit atts f r h] at hv
  exact fun fuel' hle => c2Recover_persist R o ov e f fuel' v hv hle

/-! ## Under determination -/

/-- **Under `DeterminedByData`, the search eventually stops with the singleton containing the actual label**: at an
authentic ODD input there are a limit L, an attempt list and a stopping fuel f such that every limit at least L
returns the completed result at f, whose labels are the singleton of the input's actual crossing label at e. The
determination hypothesis belongs to this theorem only. -/
theorem determinedByData_c2LabelSearch_eventually (hD : DeterminedByData) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge)
    (hi : i % 2 = 1) (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) :
    ∃ L atts f, ∀ limit, L ≤ limit →
      c2LabelSearch R o ov e limit = .found atts f (c2LabelSurvey R o ov e f) ∧
      (c2LabelSurvey R o ov e f).labels = some [historyParity blank blank_blockAligned i e] := by
  obtain ⟨L, atts, f, r, hL⟩ := c2LabelSearch_eventually_found i R o ov e hR ho hov
  have hfound := hL L (Nat.le_refl L)
  have hr := c2LabelSearch_found_readout R o ov e L atts f r hfound
  obtain ⟨N', hN'⟩ := determinedByData_eventually_singleton hD i R o ov e hi hR ho hov
  have hst : c2LabelSurvey R o ov e (max f N') = c2LabelSurvey R o ov e f :=
    c2LabelSurvey_stable R o ov e f (max f N') (c2LabelSearch_found_ready R o ov e L atts f r hfound)
      (Nat.le_max_left f N')
  have hlab : (c2LabelSurvey R o ov e f).labels = some [historyParity blank blank_blockAligned i e] := by
    rw [← hst]
    exact (hN' (max f N') (Nat.le_max_right f N')).1
  refine ⟨L, atts, f, fun limit hl => ⟨?_, hlab⟩⟩
  rw [← hr]
  exact hL limit hl

/-- **Under `DeterminedByData`, the selector on the captured result returns the actual label, stably**: the search
eventually stops at f with the captured result `c2LabelSurvey R o ov e f`, the selector applied to it returns the
input's actual crossing label at e, and so does the recovery composition at every fuel at least f. -/
theorem determinedByData_c2LabelSearch_selection (hD : DeterminedByData) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge)
    (hi : i % 2 = 1) (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) :
    ∃ L atts f, ∀ limit, L ≤ limit →
      c2LabelSearch R o ov e limit = .found atts f (c2LabelSurvey R o ov e f) ∧
      (c2LabelSurvey R o ov e f).selectSingleton = some (historyParity blank blank_blockAligned i e) ∧
      ∀ fuel', f ≤ fuel' → (c2Recover R o ov e fuel').answer = some (historyParity blank blank_blockAligned i e) := by
  obtain ⟨L, atts, f, hL⟩ := determinedByData_c2LabelSearch_eventually hD i R o ov e hi hR ho hov
  have hsel : (c2LabelSurvey R o ov e f).selectSingleton = some (historyParity blank blank_blockAligned i e) :=
    (selectSingleton_eq_some_iff _ _).mpr (hL L (Nat.le_refl L)).2
  exact ⟨L, atts, f, fun limit hl => ⟨(hL limit hl).1, hsel,
    fun fuel' hle => c2Recover_persist R o ov e f fuel' _ hsel hle⟩⟩

end TurmiteLean.Parity
