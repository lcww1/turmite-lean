import TurmiteLean.Parity.C2Search

/-!
# C2 recovery, part 3: the account of a whole search execution

Item 4 of the m6-c2-recovery commission.

**The external transcript of a search.** The search repeats the reviewed observer once per attempted trial, so its
transcript `C2SearchResult.transcript` is the CHRONOLOGICAL CONCATENATION of the actual attempted readouts'
transcripts, the unsuccessful attempts and the stopping attempt included: never the final attempt's transcript
alone, and no repeated question is deduplicated (`c2LabelSearch_transcript_eq`, `mem_c2LabelSearch_transcript`,
`c2LabelSearch_transcript_succ_of_exhausted`, `c2LabelSearch_transcript_succ_of_found`).

**The comparison-read account of a search.** `C2SearchResult.reads` concatenates the actual comparison-read accounts
of the attempted readouts, in order, each read tagged by its TRIAL FUEL while keeping its candidate position and its
own local read position, `(trial fuel, candidate position, C2Read)`. It is kept distinct from the inherited observer
access accounting (the transcript above).

**What is proved.** Lawfulness and recorded-answer correctness of every question of the whole transcript
(`c2LabelSearch_transcript_lawful`, `c2LabelSearch_transcript_agrees`, attempt by attempt through the reviewed
`observation_transcript_lawful` and `observation_transcript_agrees`); finite bounds obtained by SUMMING the attempted
executions' reviewed accounts (`c2LabelSearch_transcript_length`, `c2LabelSearch_transcript_length_le` with the
per-attempt account `observation_transcript_length_le`, `c2LabelSearch_reads_length`,
`c2LabelSearch_reads_length_le`). The single-observation query bound is NOT claimed for the whole search, and the
attempt-count bound `limit + 1` is not an elementary-operation bound. Search footprint determinism is derived from
agreement on the first search execution's ENTIRE recorded external transcript (`c2LabelSearch_det`): the attempted
readouts, the stopping decisions, the stopping fuel, the result and the accounting are equal
(`c2LabelSearch_det_chain`); no intermediate execution equality is assumed, every equality being derived from the
agreement hypothesis, attempt by attempt, through the reviewed `c2LabelSurvey_det`.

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

/-! ## The whole-search accounting -/

/-- **The external transcript of a search**: the chronological concatenation of the transcripts of ALL attempted
readouts (the unsuccessful attempts and the stopping attempt included), with no deduplication. -/
def C2SearchResult.transcript (s : C2SearchResult) : List Query :=
  (s.attempts.map (fun a => a.readout.transcript)).flatten

/-- **The comparison-read account of a search**: the concatenation of the attempted readouts' comparison-read
accounts, in order, each read tagged by its trial fuel, keeping its candidate position and its own local read
position. -/
def C2SearchResult.reads (s : C2SearchResult) : List (Nat × Nat × C2Read) :=
  s.attempts.flatMap (fun a => a.readout.reads.map (fun q => (a.fuel, q.1, q.2)))

/-- The summed read bound of a search: the sum of the attempted readouts' reviewed read bounds. -/
def C2SearchResult.readBound (s : C2SearchResult) : Nat :=
  (s.attempts.map (fun a => a.readout.readBound)).sum

/-! ## Two list facts -/

/-- Summing a pointwise smaller function over a list gives a smaller sum. -/
theorem c2_sum_map_le_sum_map {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-- The concatenated transcript of an attempt list with one more attempt appended. -/
theorem c2_attempts_transcript_append (atts : List C2SearchAttempt) (a : C2SearchAttempt) :
    ((atts ++ [a]).map (fun a => a.readout.transcript)).flatten =
      (atts.map (fun a => a.readout.transcript)).flatten ++ a.readout.transcript := by
  rw [List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]

/-! ## The transcript of a search -/

/-- **The transcript is the concatenation of the observer transcripts of the attempted trial fuels**, in order. -/
theorem c2LabelSearch_transcript_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e limit).transcript =
      ((c2LabelSearch R o ov e limit).attempts.map (fun a => (observation R o ov a.fuel).transcript)).flatten := by
  have hmap : (c2LabelSearch R o ov e limit).attempts.map (fun a => a.readout.transcript) =
      (c2LabelSearch R o ov e limit).attempts.map (fun a => (observation R o ov a.fuel).transcript) :=
    List.map_congr_left (fun a ha => by
      rw [c2LabelSearch_attempts_provenance R o ov e limit a ha, c2LabelSurvey_transcript])
  show ((c2LabelSearch R o ov e limit).attempts.map (fun a => a.readout.transcript)).flatten = _
  rw [hmap]

/-- The transcript of a completed search: the observer transcripts at the trial fuels `0, 1, …, f`, the stopping one
included. -/
theorem c2LabelSearch_transcript_of_found (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) :
    (c2LabelSearch R o ov e limit).transcript =
      ((List.range (f + 1)).map (fun k => (observation R o ov k).transcript)).flatten := by
  rw [c2LabelSearch_transcript_eq, h, C2SearchResult.attempts_found,
    (c2LabelSearch_found_attempts R o ov e limit atts f r h).2, List.map_map]
  rfl

/-- The transcript of an exhausted search: the observer transcripts at every trial fuel `0, 1, …, limit`. -/
theorem c2LabelSearch_transcript_of_exhausted (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (h : c2LabelSearch R o ov e limit = .exhausted atts) :
    (c2LabelSearch R o ov e limit).transcript =
      ((List.range (limit + 1)).map (fun k => (observation R o ov k).transcript)).flatten := by
  rw [c2LabelSearch_transcript_eq, h, C2SearchResult.attempts_exhausted,
    (c2LabelSearch_exhausted_attempts R o ov e limit atts h).2, List.map_map]
  rfl

/-- The transcript at limit 0 is the one observer transcript at trial fuel 0. -/
theorem c2LabelSearch_transcript_zero (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) :
    (c2LabelSearch R o ov e 0).transcript = (c2LabelSurvey R o ov e 0).transcript := by
  show ((c2LabelSearch R o ov e 0).attempts.map (fun a => a.readout.transcript)).flatten = _
  rw [c2LabelSearch_zero_attempts, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]

/-- **After exhaustion the next limit appends exactly the new attempt's transcript.** -/
theorem c2LabelSearch_transcript_succ_of_exhausted (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (h : c2LabelSearch R o ov e limit = .exhausted atts) :
    (c2LabelSearch R o ov e (limit + 1)).transcript =
      (c2LabelSearch R o ov e limit).transcript ++ (c2LabelSurvey R o ov e (limit + 1)).transcript := by
  have key : (c2LabelSearch R o ov e (limit + 1)).attempts =
      (c2LabelSearch R o ov e limit).attempts ++ [⟨limit + 1, c2LabelSurvey R o ov e (limit + 1)⟩] := by
    rw [h, C2SearchResult.attempts_exhausted]
    cases hc : (c2LabelSurvey R o ov e (limit + 1)).isComplete with
    | true =>
      exact congrArg C2SearchResult.attempts (c2LabelSearch_succ_of_exhausted_complete R o ov e limit atts h hc)
    | false =>
      exact congrArg C2SearchResult.attempts (c2LabelSearch_succ_of_exhausted_incomplete R o ov e limit atts h hc)
  show ((c2LabelSearch R o ov e (limit + 1)).attempts.map (fun a => a.readout.transcript)).flatten =
    ((c2LabelSearch R o ov e limit).attempts.map (fun a => a.readout.transcript)).flatten ++ _
  rw [key, c2_attempts_transcript_append]

/-- **After completion the next limit adds nothing** to the transcript (no trial after the stop is accounted for). -/
theorem c2LabelSearch_transcript_succ_of_found (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) :
    (c2LabelSearch R o ov e (limit + 1)).transcript = (c2LabelSearch R o ov e limit).transcript := by
  rw [c2LabelSearch_succ_of_found R o ov e limit atts f r h, h]

/-- The transcript at the next limit extends the transcript at this limit (unchanged, or the new attempt's transcript
appended): the prefix fact behind search footprint determinism. -/
theorem c2LabelSearch_transcript_succ (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e (limit + 1)).transcript = (c2LabelSearch R o ov e limit).transcript ∨
      (c2LabelSearch R o ov e (limit + 1)).transcript =
        (c2LabelSearch R o ov e limit).transcript ++ (c2LabelSurvey R o ov e (limit + 1)).transcript := by
  cases hs : c2LabelSearch R o ov e limit with
  | found atts f r =>
    refine Or.inl ?_
    rw [← hs]
    exact c2LabelSearch_transcript_succ_of_found R o ov e limit atts f r hs
  | exhausted atts =>
    refine Or.inr ?_
    rw [← hs]
    exact c2LabelSearch_transcript_succ_of_exhausted R o ov e limit atts hs

/-- **Membership in the whole transcript**: a question of the search transcript is a question of the observer
transcript at the trial fuel of some attempted trial. -/
theorem mem_c2LabelSearch_transcript (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) (q : Query) :
    q ∈ (c2LabelSearch R o ov e limit).transcript ↔
      ∃ a ∈ (c2LabelSearch R o ov e limit).attempts, q ∈ (observation R o ov a.fuel).transcript := by
  rw [c2LabelSearch_transcript_eq, List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hq⟩
    obtain ⟨a, ha, hal⟩ := List.mem_map.mp hl
    subst hal
    exact ⟨a, ha, hq⟩
  · rintro ⟨a, ha, hq⟩
    exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, hq⟩

/-- **Lawfulness of the whole search transcript**: every question is lawful for the original record. -/
theorem c2LabelSearch_transcript_lawful (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    ∀ q ∈ (c2LabelSearch R o ov e limit).transcript, q.Lawful R := by
  intro q hq
  obtain ⟨a, _, hqa⟩ := (mem_c2LabelSearch_transcript R o ov e limit q).mp hq
  exact observation_transcript_lawful R o ov a.fuel q hqa

/-- **Recorded-answer correctness of the whole search transcript**: every recorded answer is the answer of the
oracles that produced it. -/
theorem c2LabelSearch_transcript_agrees (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    ∀ q ∈ (c2LabelSearch R o ov e limit).transcript, q.AgreesWith R o ov := by
  intro q hq
  obtain ⟨a, _, hqa⟩ := (mem_c2LabelSearch_transcript R o ov e limit q).mp hq
  exact observation_transcript_agrees R o ov a.fuel q hqa

/-! ## Finite bounds, by summing the attempted executions' reviewed accounts -/

/-- **The reviewed per-attempt account**: one observation makes at most `fuel` exploration questions (at most one per
lookup, at most one lookup per fuel unit) and at most one rotor question per cell of E. This bound is for ONE
observation; the search's bound is the sum over its attempts. -/
theorem observation_transcript_length_le (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (observation R o ov fuel).transcript.length ≤ fuel + (exploration R ov fuel).positives.length := by
  have h1 := exploration_externalQuestions_le R ov fuel
  have h2 := exploration_lookups_le_fuel R ov fuel
  have h3 := observation_rotorQuestions_le R o ov fuel
  rw [observation_transcript_length]
  omega

/-- **The transcript length is the sum of the attempted observations' transcript lengths.** -/
theorem c2LabelSearch_transcript_length (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e limit).transcript.length =
      ((c2LabelSearch R o ov e limit).attempts.map (fun a => (observation R o ov a.fuel).transcript.length)).sum := by
  rw [c2LabelSearch_transcript_eq, List.length_flatten, List.map_map]
  rfl

/-- **The whole-search transcript bound is the SUM of the reviewed per-attempt bounds** over the actual attempts. It is
not the single-observation bound, and the attempt count (at most `limit + 1`) is not an elementary-operation bound. -/
theorem c2LabelSearch_transcript_length_le (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e limit).transcript.length ≤
      ((c2LabelSearch R o ov e limit).attempts.map (fun a => a.fuel + (exploration R ov a.fuel).positives.length)).sum := by
  rw [c2LabelSearch_transcript_length]
  exact c2_sum_map_le_sum_map _ _ _ (fun a _ => observation_transcript_length_le R o ov a.fuel)

/-- **The comparison-read account is the trial-fuel-tagged concatenation of the attempted populations' accounts.** -/
theorem c2LabelSearch_reads_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e limit).reads =
      (c2LabelSearch R o ov e limit).attempts.flatMap
        (fun a => (c2Survey R o ov a.fuel).reads.map (fun q => (a.fuel, q.1, q.2))) := by
  have hmap : (c2LabelSearch R o ov e limit).attempts.map
        (fun a => a.readout.reads.map (fun q => (a.fuel, q.1, q.2))) =
      (c2LabelSearch R o ov e limit).attempts.map
        (fun a => (c2Survey R o ov a.fuel).reads.map (fun q => (a.fuel, q.1, q.2))) :=
    List.map_congr_left (fun a ha => by rw [c2LabelSearch_attempts_provenance R o ov e limit a ha, c2LabelSurvey_reads])
  show (c2LabelSearch R o ov e limit).attempts.flatMap (fun a => a.readout.reads.map (fun q => (a.fuel, q.1, q.2))) = _
  rw [List.flatMap_def, List.flatMap_def, hmap]

/-- The read-account length is the sum of the attempted populations' account lengths. -/
theorem c2LabelSearch_reads_length (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e limit).reads.length =
      ((c2LabelSearch R o ov e limit).attempts.map (fun a => (c2Survey R o ov a.fuel).reads.length)).sum := by
  rw [c2LabelSearch_reads_eq, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro a _
  exact List.length_map _

/-- The read bound of a search is the sum of the attempted populations' reviewed read bounds. -/
theorem c2LabelSearch_readBound_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e limit).readBound =
      ((c2LabelSearch R o ov e limit).attempts.map (fun a => (c2Survey R o ov a.fuel).readBound)).sum := by
  have hmap : (c2LabelSearch R o ov e limit).attempts.map (fun a => a.readout.readBound) =
      (c2LabelSearch R o ov e limit).attempts.map (fun a => (c2Survey R o ov a.fuel).readBound) :=
    List.map_congr_left (fun a ha => by
      rw [c2LabelSearch_attempts_provenance R o ov e limit a ha, c2LabelSurvey_readBound])
  show ((c2LabelSearch R o ov e limit).attempts.map (fun a => a.readout.readBound)).sum = _
  rw [hmap]

/-- **The read account is bounded by the summed reviewed per-attempt bounds** (`c2Population_reads_length_le` for
each attempted population). -/
theorem c2LabelSearch_reads_length_le (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e limit).reads.length ≤ (c2LabelSearch R o ov e limit).readBound := by
  rw [c2LabelSearch_reads_length, c2LabelSearch_readBound_eq]
  exact c2_sum_map_le_sum_map _ _ _ (fun a _ => c2Population_reads_length_le R (observation R o ov a.fuel) a.fuel)

/-! ## Search footprint determinism -/

/-- **Search footprint determinism**, for fixed R and e, from agreement on the first search execution's ENTIRE
recorded external transcript. By induction on the limit: the transcript at a smaller limit is a prefix of the whole
(`c2LabelSearch_transcript_succ`), so the induction hypothesis applies; after completion both executions return the
same completed result; after exhaustion the new attempt's transcript is part of the whole, so the reviewed
`c2LabelSurvey_det` gives equal readouts at the new trial fuel, hence equal Boolean tests and equal results. No
intermediate execution equality is assumed. -/
theorem c2LabelSearch_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (h : ∀ q ∈ (c2LabelSearch R o ov e limit).transcript, q.AgreesWith R o' ov') :
    c2LabelSearch R o' ov' e limit = c2LabelSearch R o ov e limit := by
  induction limit with
  | zero =>
    have hd : c2LabelSurvey R o' ov' e 0 = c2LabelSurvey R o ov e 0 :=
      c2LabelSurvey_det R o o' ov ov' e 0 (fun q hq => h q (by
        rw [c2LabelSearch_transcript_zero, c2LabelSurvey_transcript]
        exact hq))
    cases hc : (c2LabelSurvey R o ov e 0).isComplete with
    | true =>
      rw [c2LabelSearch_zero_of_complete R o ov e hc,
        c2LabelSearch_zero_of_complete R o' ov' e ((congrArg C2LabelReadout.isComplete hd).trans hc), hd]
    | false =>
      rw [c2LabelSearch_zero_of_incomplete R o ov e hc,
        c2LabelSearch_zero_of_incomplete R o' ov' e ((congrArg C2LabelReadout.isComplete hd).trans hc), hd]
  | succ limit ih =>
    have hpre : ∀ q ∈ (c2LabelSearch R o ov e limit).transcript, q.AgreesWith R o' ov' := by
      intro q hq
      apply h q
      rcases c2LabelSearch_transcript_succ R o ov e limit with heq | heq
      · rw [heq]
        exact hq
      · rw [heq]
        exact List.mem_append_left _ hq
    have hlim := ih hpre
    cases hs : c2LabelSearch R o ov e limit with
    | found atts f r =>
      rw [c2LabelSearch_succ_of_found R o ov e limit atts f r hs,
        c2LabelSearch_succ_of_found R o' ov' e limit atts f r (hlim.trans hs)]
    | exhausted atts =>
      have hnew : ∀ q ∈ (observation R o ov (limit + 1)).transcript, q.AgreesWith R o' ov' := by
        intro q hq
        apply h q
        rw [c2LabelSearch_transcript_succ_of_exhausted R o ov e limit atts hs, c2LabelSurvey_transcript]
        exact List.mem_append_right _ hq
      have hd := c2LabelSurvey_det R o o' ov ov' e (limit + 1) hnew
      have hs' := hlim.trans hs
      cases hc : (c2LabelSurvey R o ov e (limit + 1)).isComplete with
      | true =>
        rw [c2LabelSearch_succ_of_exhausted_complete R o ov e limit atts hs hc,
          c2LabelSearch_succ_of_exhausted_complete R o' ov' e limit atts hs'
            ((congrArg C2LabelReadout.isComplete hd).trans hc), hd]
      | false =>
        rw [c2LabelSearch_succ_of_exhausted_incomplete R o ov e limit atts hs hc,
          c2LabelSearch_succ_of_exhausted_incomplete R o' ov' e limit atts hs'
            ((congrArg C2LabelReadout.isComplete hd).trans hc), hd]

/-- **Equal attempted readouts, equal stopping decisions, equal stopping fuel, equal result and equal accounting**,
each from the one search equality `c2LabelSearch_det`. -/
theorem c2LabelSearch_det_chain (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (h : ∀ q ∈ (c2LabelSearch R o ov e limit).transcript, q.AgreesWith R o' ov') :
    (c2LabelSearch R o' ov' e limit).attempts = (c2LabelSearch R o ov e limit).attempts ∧
      (c2LabelSearch R o' ov' e limit).attempts.map C2SearchAttempt.readout =
        (c2LabelSearch R o ov e limit).attempts.map C2SearchAttempt.readout ∧
      (c2LabelSearch R o' ov' e limit).attempts.map (fun a => a.readout.isComplete) =
        (c2LabelSearch R o ov e limit).attempts.map (fun a => a.readout.isComplete) ∧
      (c2LabelSearch R o' ov' e limit).isFound = (c2LabelSearch R o ov e limit).isFound ∧
      (c2LabelSearch R o' ov' e limit).stopFuel = (c2LabelSearch R o ov e limit).stopFuel ∧
      (c2LabelSearch R o' ov' e limit).result = (c2LabelSearch R o ov e limit).result ∧
      (c2LabelSearch R o' ov' e limit).transcript = (c2LabelSearch R o ov e limit).transcript ∧
      (c2LabelSearch R o' ov' e limit).reads = (c2LabelSearch R o ov e limit).reads ∧
      (c2LabelSearch R o' ov' e limit).readBound = (c2LabelSearch R o ov e limit).readBound := by
  have hd := c2LabelSearch_det R o o' ov ov' e limit h
  exact ⟨congrArg C2SearchResult.attempts hd, congrArg (fun s => s.attempts.map C2SearchAttempt.readout) hd,
    congrArg (fun s => s.attempts.map (fun a => a.readout.isComplete)) hd, congrArg C2SearchResult.isFound hd,
    congrArg C2SearchResult.stopFuel hd, congrArg C2SearchResult.result hd, congrArg C2SearchResult.transcript hd,
    congrArg C2SearchResult.reads hd, congrArg C2SearchResult.readBound hd⟩

end TurmiteLean.Parity
