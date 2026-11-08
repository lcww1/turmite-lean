import TurmiteLean.Parity.C2ReadOrder

/-!
# The C2 population, part 2: the finite candidate population of one captured observation

Items 2 and 3 of the m6-c2-population commission.

**The construction (item 2).** `C2Receipt D` pairs an ORIGINAL generated candidate (its captured time and finite
replay state, unchanged) with its comparison outcome. `C2Population` has two constructors: `observationIncomplete s`
(the captured observation is exhausted; the captured exploration state is retained, and nothing else) and
`assembled obs receipts` (a completed observation and the receipts of all its generated candidates, in order).
`c2Receipts R obs fuel` takes the reviewed `blankReplay` on the observation's own positive list and compares EVERY
generated candidate with the reviewed `c2Compare` on the SAME captured observation; candidates are never
deduplicated, filtered or reordered, even when their symbol tables coincide. `c2Population R obs fuel` matches the
observation FIRST: its exhausted arm mentions no replay, receipt or comparison (the exhausted-observation gate). The
public composition `c2Survey R o ov fuel` invokes the reviewed observer `observation` once, with the original
restricted oracles and one public fuel, and assembles the population of its captured result with the same fuel.

**Projections.** `C2Population.observation`; `.transcript`, the ONE observer transcript, projected (the copies of the
observation inside the outcomes are never concatenated); `.outcomes`; `.ready`, a completed observation AND every
comparison definitive (the exhausted constructor is never ready, so no vacuous readiness); `.acceptedPositions`,
`.rejectedPositions` and `.incompletePositions`, kept apart (an incomplete comparison is never a rejection);
`.reads`, the tagged account of the new comparison reads; `.readBound`. `.times` and `.tables` are PROVENANCE
projections used in statements only: candidate times and the crossing-parity rows of the replay states never enter
a comparison, readiness or acceptance definition.

**The account (item 3).** `c2TagReads` tags each comparison's own ordered account (empty for an incomplete outcome)
with the candidate position, keeping each read's local position; the population account is the concatenation over
the outcomes in order (`c2Population_reads_concat`, `c2TagReads_eq_flatMap`, `c2TagReads_map_snd`) and is kept
separate from the observer's transcript. Generated-domain membership, guarded π access and the read-order adjacency
of `C2ReadOrder.lean` are lifted to it, and its finite bound is the sum of the reviewed per-candidate bounds
(`c2Population_reads_length_le`). For fixed R, agreement on the first execution's external transcript gives, in
order, equal observations, positive lists, replay candidates (an explicit `HEq` transport, with the non-dependent
data), outcomes, readiness, accepted positions and stored-read accounts (`c2Survey_det_chain`).

Scope. The adopted M2 construction and the M1 reading (individual pointwise stored-field or domain reads, all inside
the reviewed boundary `c2ReadsOf`, reused unchanged) are continued within their recorded scope. U1 remains
unresolved: this is a mathematical operational model, not a claim of executable stored-record access. Everything is
symbolic: no concrete trajectory or candidate is evaluated, and no synthetic witness, Golly run, extraction,
empirical validation, push, amendment of earlier commits or Addendum 4 work is involved. The correctness theorems are
conditional on input authenticity: neither readiness nor acceptance is an authenticity test. The coverage theorem is
representative coverage, not an enumeration of every compatible return index, and nonemptiness is claimed only for
an authentic ODD input. Not done here: no candidate labels, no Λ, no procedure P, no achievement (c), no
determination or non-determination assertion on R, no parity recovery, no residual elimination and no empirical
execution.
-/

namespace TurmiteLean.Parity

/-! ## Receipts and the population -/

/-- **One receipt per generated candidate**: the ORIGINAL candidate (its captured time and its finite replay state,
unchanged: no projection and no deduplication) and the outcome of its comparison against the captured observation. -/
structure C2Receipt (D : List Cell) where
  /-- The original generated candidate (time and finite state), exactly as the reviewed replay produced it. -/
  candidate : Nat × BlankReplayState (dedupCells D)
  /-- The outcome of the reviewed comparison of this candidate's finite symbols against the captured observation. -/
  outcome : C2Outcome

/-- **The candidate population of one captured observation.** -/
inductive C2Population where
  /-- The captured observation is exhausted: an explicit incomplete population retaining the captured exploration
  state (queue, discovered cells, processed cells and transcript) and nothing else; no candidate is replayed and no
  comparison read is made. -/
  | observationIncomplete (s : ExploreState)
  /-- A completed observation and the receipts of ALL its generated candidates, in the replay's order. -/
  | assembled (obs : Observation) (receipts : List (C2Receipt obs.state.positives))

/-- **The inner construction, receipts**: one reviewed comparison `c2Compare` per generated candidate of the reviewed
blank replay on the observation's OWN positive list, on the SAME captured observation and with the candidate's finite
symbols only (`tableOfSnapshot` of its state); the receipts keep the original candidates, in the replay's order. -/
noncomputable def c2Receipts (R : StoredArcState) (obs : Observation) (fuel : Nat) :
    List (C2Receipt obs.state.positives) :=
  (blankReplay obs.state.positives).candidates.map (fun c => ⟨c, c2Compare R obs (tableOfSnapshot c.2) fuel⟩)

/-- **The inner construction, population.** The observation is matched FIRST: an exhausted observation gives the
explicit incomplete population retaining its captured state, with no candidate replay, no comparison and no read; a
completed observation gives the receipts of every generated candidate. The captured observation and the geometry fuel
are separate inputs here, for the proofs; the public composition `c2Survey` supplies one fuel to both. -/
noncomputable def c2Population (R : StoredArcState) (obs : Observation) (fuel : Nat) : C2Population :=
  match obs with
  | .exhausted s => .observationIncomplete s
  | .completed s rotors qs => .assembled (.completed s rotors qs) (c2Receipts R (.completed s rotors qs) fuel)

/-- **The public composition**: the reviewed observer `observation` is invoked ONCE, on the original restricted rotor
and visitedness oracles with the public fuel, and the population of its captured result is assembled with the SAME
fuel as geometry fuel. Operational inputs: the record, the two oracles and one public fuel, and nothing else. -/
noncomputable def c2Survey (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) : C2Population :=
  c2Population R (observation R o ov fuel) fuel

/-! ## Projections of a population (plain functions of the population) -/

/-- The captured observation of a population (an incomplete population's is the exhausted observation of its
retained state). -/
def C2Population.observation : C2Population → Observation
  | .observationIncomplete s => .exhausted s
  | .assembled obs _ => obs

/-- **The ONE external transcript**: the captured observation's own, projected. Replay, geometry and comparison add
no question, and the copies of the observation retained inside the comparison outcomes are never concatenated. -/
def C2Population.transcript (p : C2Population) : List Query := p.observation.transcript

/-- The comparison outcomes, in the candidates' order (none for an incomplete population). -/
def C2Population.outcomes : C2Population → List C2Outcome
  | .observationIncomplete _ => []
  | .assembled _ rs => rs.map C2Receipt.outcome

/-- PROVENANCE, used in statements only: the captured candidate times, in order. No comparison, readiness or
acceptance definition reads them. -/
def C2Population.times : C2Population → List Nat
  | .observationIncomplete _ => []
  | .assembled _ rs => rs.map (fun r => r.candidate.1)

/-- PROVENANCE, used in statements only: the candidates' decoded symbol tables, in order. -/
def C2Population.tables : C2Population → List SymbolTable
  | .observationIncomplete _ => []
  | .assembled _ rs => rs.map (fun r => tableOfSnapshot r.candidate.2)

/-- A definitive outcome (accepted or rejected), as a constructor match. The four incomplete outcomes are not
definitive, and never count as rejections. -/
def C2Outcome.isDefinitive : C2Outcome → Bool
  | .accepted _ _ _ _ _ _ _ _ _ => true
  | .rejected _ _ _ _ _ _ _ _ _ => true
  | .observationIncomplete _ _ => false
  | .firstIncomplete _ _ _ => false
  | .secondIncomplete _ _ _ _ _ => false
  | .fossilsIncomplete _ _ _ _ _ _ _ => false

/-- An accepted outcome, as a constructor match. -/
def C2Outcome.isAcceptedB : C2Outcome → Bool
  | .accepted _ _ _ _ _ _ _ _ _ => true
  | .rejected _ _ _ _ _ _ _ _ _ => false
  | .observationIncomplete _ _ => false
  | .firstIncomplete _ _ _ => false
  | .secondIncomplete _ _ _ _ _ => false
  | .fossilsIncomplete _ _ _ _ _ _ _ => false

/-- The reviewed per-candidate read bound, from the outcome's own retained geometry: the two count-one list lengths
plus twice the Π list length for a definitive outcome, and nothing for an incomplete one (which reads nothing). -/
def C2Outcome.readBound : C2Outcome → Nat
  | .accepted _ _ r₁ _ r₂ _ _ pi _ => (traceCountOne r₁).length + (traceCountOne r₂).length + 2 * pi.length
  | .rejected _ _ r₁ _ r₂ _ _ pi _ => (traceCountOne r₁).length + (traceCountOne r₂).length + 2 * pi.length
  | .observationIncomplete _ _ => 0
  | .firstIncomplete _ _ _ => 0
  | .secondIncomplete _ _ _ _ _ => 0
  | .fossilsIncomplete _ _ _ _ _ _ _ => 0

/-- **Readiness**: a COMPLETED observation (the exhausted constructor is never ready, whatever its receipt list)
whose every candidate comparison is definitive, accepted or rejected (an incomplete comparison blocks readiness and
is never counted as a rejection). -/
def C2Population.ready : C2Population → Bool
  | .observationIncomplete _ => false
  | .assembled _ rs => rs.all (fun r => r.outcome.isDefinitive)

/-- The accepted positions of an outcome list, counted from `i`, in order. -/
def c2AcceptedPositions : Nat → List C2Outcome → List Nat
  | _, [] => []
  | i, out :: rest => (if out.isAcceptedB then [i] else []) ++ c2AcceptedPositions (i + 1) rest

/-- The accepted positions of a population (positions in its receipt list, from 0). -/
def C2Population.acceptedPositions (p : C2Population) : List Nat := c2AcceptedPositions 0 p.outcomes

/-- A rejected outcome, as a constructor match. -/
def C2Outcome.isRejectedB : C2Outcome → Bool
  | .rejected _ _ _ _ _ _ _ _ _ => true
  | .accepted _ _ _ _ _ _ _ _ _ => false
  | .observationIncomplete _ _ => false
  | .firstIncomplete _ _ _ => false
  | .secondIncomplete _ _ _ _ _ => false
  | .fossilsIncomplete _ _ _ _ _ _ _ => false

/-- An incomplete outcome (one of the four incomplete constructors), as a constructor match. -/
def C2Outcome.isIncompleteB : C2Outcome → Bool
  | .accepted _ _ _ _ _ _ _ _ _ => false
  | .rejected _ _ _ _ _ _ _ _ _ => false
  | .observationIncomplete _ _ => true
  | .firstIncomplete _ _ _ => true
  | .secondIncomplete _ _ _ _ _ => true
  | .fossilsIncomplete _ _ _ _ _ _ _ => true

/-- The positions, counted from `i`, of the outcomes that a Boolean constructor test selects, in order. -/
def c2PositionsOf (b : C2Outcome → Bool) : Nat → List C2Outcome → List Nat
  | _, [] => []
  | i, out :: rest => (if b out then [i] else []) ++ c2PositionsOf b (i + 1) rest

/-- The rejected positions of a population (kept apart from the incomplete ones). -/
def C2Population.rejectedPositions (p : C2Population) : List Nat := c2PositionsOf C2Outcome.isRejectedB 0 p.outcomes

/-- The incomplete positions of a population (kept apart from the rejected ones). -/
def C2Population.incompletePositions (p : C2Population) : List Nat :=
  c2PositionsOf C2Outcome.isIncompleteB 0 p.outcomes

/-- **The tagged account**: each outcome's own ordered read account (empty for an incomplete outcome), each read
tagged by the candidate position and keeping its own local position inside the `C2Read`, concatenated in order. -/
def c2TagReads : Nat → List C2Outcome → List (Nat × C2Read)
  | _, [] => []
  | i, out :: rest => out.reads.map (fun e => (i, e)) ++ c2TagReads (i + 1) rest

/-- **The ordered account of the new comparison reads** of a population, tagged by candidate position. It is kept
separate from the observer's inherited access accounting (`C2Population.transcript`). -/
def C2Population.reads (p : C2Population) : List (Nat × C2Read) := c2TagReads 0 p.outcomes

/-- The summed read bound: the sum of the reviewed per-candidate bounds. -/
def C2Population.readBound (p : C2Population) : Nat := (p.outcomes.map C2Outcome.readBound).sum

/-! ## The branch equations and the projection equations -/

/-- **The exhausted-observation gate**: an exhausted observation gives the incomplete population retaining exactly its
captured state. -/
theorem c2Population_of_exhausted (R : StoredArcState) (s : ExploreState) (fuel : Nat) :
    c2Population R (.exhausted s) fuel = .observationIncomplete s :=
  rfl

/-- A completed observation gives the receipts of its generated candidates. -/
theorem c2Population_of_completed (R : StoredArcState) (s : ExploreState) (rotors : List (Cell × Rotor))
    (qs : List Query) (fuel : Nat) :
    c2Population R (.completed s rotors qs) fuel =
      .assembled (.completed s rotors qs) (c2Receipts R (.completed s rotors qs) fuel) :=
  rfl

theorem C2Population.outcomes_assembled (obs : Observation) (rs : List (C2Receipt obs.state.positives)) :
    (C2Population.assembled obs rs).outcomes = rs.map C2Receipt.outcome :=
  rfl

theorem C2Population.ready_assembled (obs : Observation) (rs : List (C2Receipt obs.state.positives)) :
    (C2Population.assembled obs rs).ready = rs.all (fun r => r.outcome.isDefinitive) :=
  rfl

theorem c2AcceptedPositions_cons (i : Nat) (out : C2Outcome) (rest : List C2Outcome) :
    c2AcceptedPositions i (out :: rest) = (if out.isAcceptedB then [i] else []) ++ c2AcceptedPositions (i + 1) rest :=
  rfl

/-! ## The outcome predicates as Booleans -/

/-- `isDefinitive` is exactly accepted-or-rejected. -/
theorem C2Outcome.isDefinitive_iff (out : C2Outcome) : out.isDefinitive = true ↔ out.IsAccepted ∨ out.IsRejected := by
  cases out
  all_goals first
    | exact ⟨fun _ => Or.inl trivial, fun _ => rfl⟩
    | exact ⟨fun _ => Or.inr trivial, fun _ => rfl⟩
    | exact ⟨fun h => absurd h Bool.false_ne_true, fun h => h.elim (fun a => False.elim a) (fun b => False.elim b)⟩

/-- **Incomplete versus definitive**: `isDefinitive` is false exactly on the four incomplete outcomes. -/
theorem C2Outcome.isDefinitive_eq_false_iff (out : C2Outcome) : out.isDefinitive = false ↔ out.IsIncomplete := by
  cases out
  all_goals first
    | exact ⟨fun _ => trivial, fun _ => rfl⟩
    | exact ⟨fun h => absurd h.symm Bool.false_ne_true, fun h => False.elim h⟩

/-- `isAcceptedB` is exactly acceptance. -/
theorem C2Outcome.isAcceptedB_iff (out : C2Outcome) : out.isAcceptedB = true ↔ out.IsAccepted := by
  cases out
  all_goals first
    | exact ⟨fun _ => trivial, fun _ => rfl⟩
    | exact ⟨fun h => absurd h Bool.false_ne_true, fun h => False.elim h⟩

/-- `isRejectedB` is exactly rejection. -/
theorem C2Outcome.isRejectedB_iff (out : C2Outcome) : out.isRejectedB = true ↔ out.IsRejected := by
  cases out
  all_goals first
    | exact ⟨fun _ => trivial, fun _ => rfl⟩
    | exact ⟨fun h => absurd h Bool.false_ne_true, fun h => False.elim h⟩

/-- `isIncompleteB` is exactly incompleteness. -/
theorem C2Outcome.isIncompleteB_iff (out : C2Outcome) : out.isIncompleteB = true ↔ out.IsIncomplete := by
  cases out
  all_goals first
    | exact ⟨fun _ => trivial, fun _ => rfl⟩
    | exact ⟨fun h => absurd h Bool.false_ne_true, fun h => False.elim h⟩

/-! ## One receipt per generated candidate (item 2) -/

/-- One receipt per generated candidate. -/
theorem c2Receipts_length (R : StoredArcState) (obs : Observation) (fuel : Nat) :
    (c2Receipts R obs fuel).length = (blankReplay obs.state.positives).candidates.length :=
  List.length_map _

/-- **Positional correspondence of the receipts**: the n-th receipt is the n-th generated candidate, unchanged, with
the comparison of that candidate. -/
theorem c2Receipts_getElem (R : StoredArcState) (obs : Observation) (fuel : Nat) (n : Nat)
    (h : n < (blankReplay obs.state.positives).candidates.length) :
    (c2Receipts R obs fuel)[n]'(by rw [c2Receipts_length]; exact h) =
      ⟨(blankReplay obs.state.positives).candidates[n]'h,
        c2Compare R obs (tableOfSnapshot ((blankReplay obs.state.positives).candidates[n]'h).2) fuel⟩ :=
  List.getElem_map _

/-- **The candidates of the receipts are the raw generated candidate list**: none dropped, merged, reordered or
deduplicated, whatever their symbol tables. -/
theorem c2Receipts_candidates (R : StoredArcState) (obs : Observation) (fuel : Nat) :
    (c2Receipts R obs fuel).map C2Receipt.candidate = (blankReplay obs.state.positives).candidates :=
  List.map_map.trans (List.map_id'' (fun _ => rfl) _)

/-- The outcomes of the receipts are the comparisons of the generated candidates, in order. -/
theorem c2Receipts_outcomes (R : StoredArcState) (obs : Observation) (fuel : Nat) :
    (c2Receipts R obs fuel).map C2Receipt.outcome =
      (blankReplay obs.state.positives).candidates.map (fun c => c2Compare R obs (tableOfSnapshot c.2) fuel) :=
  List.map_map

/-- Membership of a receipt: a generated candidate with its own comparison. -/
theorem mem_c2Receipts (R : StoredArcState) (obs : Observation) (fuel : Nat) (r : C2Receipt obs.state.positives) :
    r ∈ c2Receipts R obs fuel ↔
      r.candidate ∈ (blankReplay obs.state.positives).candidates ∧
        r.outcome = c2Compare R obs (tableOfSnapshot r.candidate.2) fuel := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact ⟨hc, rfl⟩
  · rintro ⟨hc, ho⟩
    have e : r = ⟨r.candidate, c2Compare R obs (tableOfSnapshot r.candidate.2) fuel⟩ := by
      cases r with
      | mk c out =>
        show C2Receipt.mk c out = C2Receipt.mk c (c2Compare R obs (tableOfSnapshot c.2) fuel)
        rw [show out = c2Compare R obs (tableOfSnapshot c.2) fuel from ho]
    rw [e]
    exact List.mem_map_of_mem hc

/-- The receipt list is empty exactly when the replay generated no candidate. -/
theorem c2Receipts_nil_iff (R : StoredArcState) (obs : Observation) (fuel : Nat) :
    c2Receipts R obs fuel = [] ↔ (blankReplay obs.state.positives).candidates = [] :=
  List.map_eq_nil_iff

/-! ## The population and its projections (item 2) -/

/-- The population's observation is the captured one. -/
theorem c2Population_observation (R : StoredArcState) (obs : Observation) (fuel : Nat) :
    (c2Population R obs fuel).observation = obs := by
  cases obs <;> rfl

/-- **The population's external transcript is the captured observation's own.** -/
theorem c2Population_transcript (R : StoredArcState) (obs : Observation) (fuel : Nat) :
    (c2Population R obs fuel).transcript = obs.transcript :=
  congrArg Observation.transcript (c2Population_observation R obs fuel)

/-- An exhausted observation has no comparison outcome. -/
theorem c2Population_outcomes_of_exhausted (R : StoredArcState) (s : ExploreState) (fuel : Nat) :
    (c2Population R (.exhausted s) fuel).outcomes = [] :=
  rfl

/-- On a completed observation the outcomes are the comparisons of the generated candidates, in order. -/
theorem c2Population_outcomes_of_completed (R : StoredArcState) (s : ExploreState) (rotors : List (Cell × Rotor))
    (qs : List Query) (fuel : Nat) :
    (c2Population R (.completed s rotors qs) fuel).outcomes =
      (blankReplay s.positives).candidates.map (fun c => c2Compare R (.completed s rotors qs) (tableOfSnapshot c.2) fuel) :=
  c2Receipts_outcomes R (.completed s rotors qs) fuel

/-- On a completed observation, one outcome per generated candidate. -/
theorem c2Population_outcomes_length (R : StoredArcState) (obs : Observation) (fuel : Nat) (hc : obs.IsComplete) :
    (c2Population R obs fuel).outcomes.length = (blankReplay obs.state.positives).candidates.length := by
  cases obs with
  | exhausted s => exact False.elim hc
  | completed s rotors qs =>
    exact (congrArg List.length (c2Population_outcomes_of_completed R s rotors qs fuel)).trans (List.length_map _)

/-- **Positional correspondence of the outcomes**: on a completed observation the n-th outcome is the comparison of
the n-th generated candidate. -/
theorem c2Population_outcomes_getElem (R : StoredArcState) (obs : Observation) (fuel : Nat) (hc : obs.IsComplete)
    (n : Nat) (h : n < (blankReplay obs.state.positives).candidates.length) :
    (c2Population R obs fuel).outcomes[n]'(by rw [c2Population_outcomes_length R obs fuel hc]; exact h) =
      c2Compare R obs (tableOfSnapshot ((blankReplay obs.state.positives).candidates[n]'h).2) fuel := by
  cases obs with
  | exhausted s => exact False.elim hc
  | completed s rotors qs =>
    exact (List.getElem_of_eq (c2Population_outcomes_of_completed R s rotors qs fuel) _).trans (List.getElem_map _)

/-- PROVENANCE kept: on a completed observation, one captured time per generated candidate. -/
theorem c2Population_times_length (R : StoredArcState) (obs : Observation) (fuel : Nat) (hc : obs.IsComplete) :
    (c2Population R obs fuel).times.length = (blankReplay obs.state.positives).candidates.length := by
  cases obs with
  | exhausted s => exact False.elim hc
  | completed s rotors qs =>
    exact (List.length_map _).trans (c2Receipts_length R (.completed s rotors qs) fuel)

/-- **PROVENANCE kept, positionally**: the n-th captured time is the n-th generated candidate's own time. -/
theorem c2Population_times_getElem (R : StoredArcState) (obs : Observation) (fuel : Nat) (hc : obs.IsComplete)
    (n : Nat) (h : n < (blankReplay obs.state.positives).candidates.length) :
    (c2Population R obs fuel).times[n]'(by rw [c2Population_times_length R obs fuel hc]; exact h) =
      ((blankReplay obs.state.positives).candidates[n]'h).1 := by
  cases obs with
  | exhausted s => exact False.elim hc
  | completed s rotors qs =>
    exact (List.getElem_map _).trans (congrArg (fun r : C2Receipt _ => r.candidate.1) (List.getElem_map _))

/-- **Membership of an outcome**: a completed observation and the comparison of one generated candidate. -/
theorem mem_c2Population_outcomes (R : StoredArcState) (obs : Observation) (fuel : Nat) (out : C2Outcome) :
    out ∈ (c2Population R obs fuel).outcomes ↔
      obs.IsComplete ∧ ∃ c ∈ (blankReplay obs.state.positives).candidates,
        out = c2Compare R obs (tableOfSnapshot c.2) fuel := by
  cases obs with
  | exhausted s => exact ⟨fun h => absurd h List.not_mem_nil, fun h => False.elim h.1⟩
  | completed s rotors qs =>
    rw [c2Population_outcomes_of_completed, List.mem_map]
    exact ⟨fun ⟨c, hcm, e⟩ => ⟨trivial, c, hcm, e.symm⟩, fun ⟨_, c, hcm, e⟩ => ⟨c, hcm, e.symm⟩⟩

/-- An exhausted observation makes no comparison read. -/
theorem c2Population_reads_of_exhausted (R : StoredArcState) (s : ExploreState) (fuel : Nat) :
    (c2Population R (.exhausted s) fuel).reads = [] :=
  rfl

/-- The account is the tagged concatenation of the outcomes' own accounts. -/
theorem c2Population_reads_eq (R : StoredArcState) (obs : Observation) (fuel : Nat) :
    (c2Population R obs fuel).reads = c2TagReads 0 (c2Population R obs fuel).outcomes :=
  rfl

/-! ## Readiness (item 2) -/

/-- **An exhausted observation is never ready** (no vacuous readiness on its empty outcome list). -/
theorem c2Population_ready_of_exhausted (R : StoredArcState) (s : ExploreState) (fuel : Nat) :
    (c2Population R (.exhausted s) fuel).ready = false :=
  rfl

/-- **Readiness, exactly**: a completed observation and every candidate comparison definitive. -/
theorem c2Population_ready_iff (R : StoredArcState) (obs : Observation) (fuel : Nat) :
    (c2Population R obs fuel).ready = true ↔
      obs.IsComplete ∧ ∀ out ∈ (c2Population R obs fuel).outcomes, out.IsAccepted ∨ out.IsRejected := by
  cases obs with
  | exhausted s => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => False.elim h.1⟩
  | completed s rotors qs =>
    rw [c2Population_of_completed, C2Population.ready_assembled, C2Population.outcomes_assembled, List.all_eq_true]
    constructor
    · intro h
      refine ⟨trivial, fun out hout => ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hout
      exact (C2Outcome.isDefinitive_iff r.outcome).mp (h r hr)
    · intro h r hr
      exact (C2Outcome.isDefinitive_iff r.outcome).mpr (h.2 r.outcome (List.mem_map_of_mem hr))

/-- **An incomplete comparison blocks readiness** (it is never counted as a rejection). -/
theorem c2Population_not_ready_of_incomplete (R : StoredArcState) (obs : Observation) (fuel : Nat)
    (h : ∃ out ∈ (c2Population R obs fuel).outcomes, out.IsIncomplete) : (c2Population R obs fuel).ready = false := by
  cases hr : (c2Population R obs fuel).ready with
  | false => rfl
  | true =>
    obtain ⟨out, hout, hinc⟩ := h
    exact absurd (((c2Population_ready_iff R obs fuel).mp hr).2 out hout) ((C2Outcome.isIncomplete_iff out).mp hinc)

/-! ## Accepted positions (item 2) -/

/-- Accepted positions, exactly: the positions (offset by `i`) of the accepted outcomes. -/
theorem mem_c2AcceptedPositions (i : Nat) (outs : List C2Outcome) (n : Nat) :
    n ∈ c2AcceptedPositions i outs ↔ ∃ m, ∃ h : m < outs.length, n = i + m ∧ (outs[m]'h).IsAccepted := by
  induction outs generalizing i with
  | nil => exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | cons out rest ih =>
    rw [c2AcceptedPositions_cons, List.mem_append, ih (i + 1)]
    have hhead : n ∈ (if out.isAcceptedB = true then [i] else []) ↔ n = i ∧ out.IsAccepted := by
      by_cases ha : out.isAcceptedB = true
      · rw [ite_eq_left ha, List.mem_singleton]
        exact ⟨fun e => ⟨e, (C2Outcome.isAcceptedB_iff out).mp ha⟩, fun h => h.1⟩
      · rw [ite_eq_right ha]
        exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd ((C2Outcome.isAcceptedB_iff out).mpr h.2) ha⟩
    rw [hhead]
    constructor
    · rintro (⟨e, ha⟩ | ⟨m, hm, e, ha⟩)
      · exact ⟨0, Nat.zero_lt_succ _, e, ha⟩
      · exact ⟨m + 1, Nat.succ_lt_succ hm, by omega, ha⟩
    · rintro ⟨m, hm, e, ha⟩
      cases m with
      | zero => exact Or.inl ⟨e, ha⟩
      | succ m => exact Or.inr ⟨m, Nat.lt_of_succ_lt_succ hm, by omega, ha⟩

theorem c2PositionsOf_cons (b : C2Outcome → Bool) (i : Nat) (out : C2Outcome) (rest : List C2Outcome) :
    c2PositionsOf b i (out :: rest) = (if b out then [i] else []) ++ c2PositionsOf b (i + 1) rest :=
  rfl

/-- The selected positions, exactly: the positions (offset by `i`) of the outcomes the test selects. -/
theorem mem_c2PositionsOf (b : C2Outcome → Bool) (i : Nat) (outs : List C2Outcome) (n : Nat) :
    n ∈ c2PositionsOf b i outs ↔ ∃ m, ∃ h : m < outs.length, n = i + m ∧ b (outs[m]'h) = true := by
  induction outs generalizing i with
  | nil => exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | cons out rest ih =>
    rw [c2PositionsOf_cons, List.mem_append, ih (i + 1)]
    have hhead : n ∈ (if b out = true then [i] else []) ↔ n = i ∧ b out = true := by
      by_cases ha : b out = true
      · rw [ite_eq_left ha, List.mem_singleton]
        exact ⟨fun e => ⟨e, ha⟩, fun h => h.1⟩
      · rw [ite_eq_right ha]
        exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.2 ha⟩
    rw [hhead]
    constructor
    · rintro (⟨e, ha⟩ | ⟨m, hm, e, ha⟩)
      · exact ⟨0, Nat.zero_lt_succ _, e, ha⟩
      · exact ⟨m + 1, Nat.succ_lt_succ hm, by omega, ha⟩
    · rintro ⟨m, hm, e, ha⟩
      cases m with
      | zero => exact Or.inl ⟨e, ha⟩
      | succ m => exact Or.inr ⟨m, Nat.lt_of_succ_lt_succ hm, by omega, ha⟩

/-- A position of the list is selected exactly when its outcome passes the test. -/
theorem c2PositionsOf_zero_mem_iff (b : C2Outcome → Bool) (outs : List C2Outcome) (n : Nat) (hn : n < outs.length) :
    n ∈ c2PositionsOf b 0 outs ↔ b (outs[n]'hn) = true := by
  rw [mem_c2PositionsOf]
  constructor
  · rintro ⟨m, hm, hnm, hb⟩
    have e : m = n := by omega
    subst e
    exact hb
  · intro hb
    exact ⟨n, hn, (Nat.zero_add n).symm, hb⟩

/-- The accepted positions are the positions selected by the acceptance test. -/
theorem c2AcceptedPositions_eq_positionsOf (i : Nat) (outs : List C2Outcome) :
    c2AcceptedPositions i outs = c2PositionsOf C2Outcome.isAcceptedB i outs := by
  induction outs generalizing i with
  | nil => rfl
  | cons out rest ih => rw [c2AcceptedPositions_cons, c2PositionsOf_cons, ih (i + 1)]

/-- **Accepted, rejected and incomplete outcomes are kept apart, position by position**: a position of the population
is in the accepted, the rejected or the incomplete list exactly when its outcome is accepted, rejected or incomplete
(the three are exclusive: `C2Outcome.not_accepted_and_rejected`, `C2Outcome.isIncomplete_iff`), so an incomplete
comparison is never a rejection. -/
theorem c2Population_mem_positions (R : StoredArcState) (obs : Observation) (fuel : Nat) (n : Nat)
    (hn : n < (c2Population R obs fuel).outcomes.length) :
    (n ∈ (c2Population R obs fuel).acceptedPositions ↔ ((c2Population R obs fuel).outcomes[n]'hn).IsAccepted) ∧
      (n ∈ (c2Population R obs fuel).rejectedPositions ↔ ((c2Population R obs fuel).outcomes[n]'hn).IsRejected) ∧
      (n ∈ (c2Population R obs fuel).incompletePositions ↔
        ((c2Population R obs fuel).outcomes[n]'hn).IsIncomplete) := by
  refine ⟨?_, ?_, ?_⟩
  · show n ∈ c2AcceptedPositions 0 (c2Population R obs fuel).outcomes ↔ _
    rw [c2AcceptedPositions_eq_positionsOf, c2PositionsOf_zero_mem_iff _ _ n hn, C2Outcome.isAcceptedB_iff]
  · show n ∈ c2PositionsOf C2Outcome.isRejectedB 0 (c2Population R obs fuel).outcomes ↔ _
    rw [c2PositionsOf_zero_mem_iff _ _ n hn, C2Outcome.isRejectedB_iff]
  · show n ∈ c2PositionsOf C2Outcome.isIncompleteB 0 (c2Population R obs fuel).outcomes ↔ _
    rw [c2PositionsOf_zero_mem_iff _ _ n hn, C2Outcome.isIncompleteB_iff]

/-- **Readiness, by positions**: a completed observation and NO incomplete position. -/
theorem c2Population_ready_iff_incomplete_nil (R : StoredArcState) (obs : Observation) (fuel : Nat) :
    (c2Population R obs fuel).ready = true ↔
      obs.IsComplete ∧ (c2Population R obs fuel).incompletePositions = [] := by
  rw [c2Population_ready_iff]
  constructor
  · rintro ⟨hc, hall⟩
    refine ⟨hc, List.eq_nil_iff_forall_not_mem.mpr (fun m hm => ?_)⟩
    obtain ⟨k, hk, _, hb⟩ := (mem_c2PositionsOf _ 0 _ m).mp hm
    exact (C2Outcome.isIncomplete_iff _).mp ((C2Outcome.isIncompleteB_iff _).mp hb) (hall _ (List.getElem_mem hk))
  · rintro ⟨hc, hnil⟩
    refine ⟨hc, fun out hout => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hout
    cases hd : ((c2Population R obs fuel).outcomes[k]'hk).isDefinitive with
    | true => exact (C2Outcome.isDefinitive_iff _).mp hd
    | false =>
      have hb : ((c2Population R obs fuel).outcomes[k]'hk).isIncompleteB = true :=
        (C2Outcome.isIncompleteB_iff _).mpr ((C2Outcome.isDefinitive_eq_false_iff _).mp hd)
      have hmem : k ∈ (c2Population R obs fuel).incompletePositions :=
        (c2PositionsOf_zero_mem_iff _ _ k hk).mpr hb
      rw [hnil] at hmem
      exact absurd hmem List.not_mem_nil

/-- The empty population of a completed observation: ready, with no receipt, no outcome, no read and no accepted
position (`c2Population_ready_of_exhausted` keeps the exhausted case NOT ready). -/
theorem c2Population_ready_of_nil (R : StoredArcState) (obs : Observation) (fuel : Nat) (hc : obs.IsComplete)
    (h : (blankReplay obs.state.positives).candidates = []) :
    (c2Population R obs fuel).ready = true ∧ c2Receipts R obs fuel = [] ∧ (c2Population R obs fuel).outcomes = [] ∧
      (c2Population R obs fuel).reads = [] ∧ (c2Population R obs fuel).acceptedPositions = [] := by
  have hrs : c2Receipts R obs fuel = [] := (c2Receipts_nil_iff R obs fuel).mpr h
  have hout : (c2Population R obs fuel).outcomes = [] := by
    cases obs with
    | exhausted s => exact False.elim hc
    | completed s rotors qs =>
      rw [c2Population_of_completed, C2Population.outcomes_assembled, hrs]
      rfl
  refine ⟨(c2Population_ready_iff R obs fuel).mpr ⟨hc, fun out hmem => ?_⟩, hrs, hout, ?_, ?_⟩
  · rw [hout] at hmem
    exact absurd hmem List.not_mem_nil
  · show c2TagReads 0 (c2Population R obs fuel).outcomes = []
    rw [hout]
    rfl
  · show c2AcceptedPositions 0 (c2Population R obs fuel).outcomes = []
    rw [hout]
    rfl

/-! ## The tagged account (item 3) -/

theorem c2TagReads_nil (i : Nat) : c2TagReads i [] = [] :=
  rfl

theorem c2TagReads_cons (i : Nat) (out : C2Outcome) (rest : List C2Outcome) :
    c2TagReads i (out :: rest) = out.reads.map (fun e => (i, e)) ++ c2TagReads (i + 1) rest :=
  rfl

/-- **An incomplete comparison contributes the EMPTY account**, and its position is still consumed. -/
theorem c2TagReads_cons_incomplete (i : Nat) (out : C2Outcome) (rest : List C2Outcome) (h : out.IsIncomplete) :
    c2TagReads i (out :: rest) = c2TagReads (i + 1) rest :=
  (congrArg (fun l : List C2Read => l.map (fun e => (i, e)) ++ c2TagReads (i + 1) rest)
    (C2Outcome.reads_of_isIncomplete out h)).trans rfl

/-- The account of a concatenation of outcome lists, with the positions shifted. -/
theorem c2TagReads_append (i : Nat) (a b : List C2Outcome) :
    c2TagReads i (a ++ b) = c2TagReads i a ++ c2TagReads (i + a.length) b := by
  induction a generalizing i with
  | nil => rfl
  | cons x xs ih =>
    show x.reads.map (fun e => (i, e)) ++ c2TagReads (i + 1) (xs ++ b) =
      (x.reads.map (fun e => (i, e)) ++ c2TagReads (i + 1) xs) ++ c2TagReads (i + (x :: xs).length) b
    rw [ih (i + 1), List.append_assoc, List.length_cons, Nat.add_assoc, Nat.add_comm 1 xs.length]

/-- **The tags are the candidate positions and the events are the outcomes' own reads.** -/
theorem mem_c2TagReads (i : Nat) (outs : List C2Outcome) (n : Nat) (e : C2Read) :
    (n, e) ∈ c2TagReads i outs ↔ ∃ m, ∃ h : m < outs.length, n = i + m ∧ e ∈ (outs[m]'h).reads := by
  induction outs generalizing i with
  | nil => exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | cons out rest ih =>
    rw [c2TagReads_cons, List.mem_append, List.mem_map, ih (i + 1)]
    constructor
    · rintro (⟨a, ha, hae⟩ | ⟨m, hm, hn, he⟩)
      · have h1 : i = n := congrArg Prod.fst hae
        have h2 : a = e := congrArg Prod.snd hae
        rw [← h1, ← h2]
        exact ⟨0, Nat.zero_lt_succ _, rfl, ha⟩
      · exact ⟨m + 1, Nat.succ_lt_succ hm, by omega, he⟩
    · rintro ⟨m, hm, hn, he⟩
      cases m with
      | zero =>
        refine Or.inl ⟨e, he, ?_⟩
        rw [hn]
        rfl
      | succ m => exact Or.inr ⟨m, Nat.lt_of_succ_lt_succ hm, by omega, he⟩

/-- **The untagged account is the ordered concatenation of the per-candidate accounts** (empty ones included). -/
theorem c2TagReads_map_snd (i : Nat) (outs : List C2Outcome) :
    (c2TagReads i outs).map Prod.snd = outs.flatMap C2Outcome.reads := by
  induction outs generalizing i with
  | nil => rfl
  | cons out rest ih =>
    rw [c2TagReads_cons, List.map_append, ih (i + 1), List.map_map, List.flatMap_cons,
      List.map_id'' (f := Prod.snd ∘ fun e : C2Read => (i, e)) (fun _ => rfl)]

/-- **The tagged account as a concatenation**: the tagged per-candidate accounts, position by position. -/
theorem c2TagReads_eq_flatMap (i : Nat) (outs : List C2Outcome) :
    c2TagReads i outs = (outs.zipIdx i).flatMap (fun p => p.1.reads.map (fun e => (p.2, e))) := by
  induction outs generalizing i with
  | nil => rfl
  | cons out rest ih =>
    rw [c2TagReads_cons, ih (i + 1), List.zipIdx_cons, List.flatMap_cons]

/-- The account's length is the sum of the per-candidate account lengths. -/
theorem c2TagReads_length (i : Nat) (outs : List C2Outcome) :
    (c2TagReads i outs).length = (outs.map (fun out => out.reads.length)).sum := by
  induction outs generalizing i with
  | nil => rfl
  | cons out rest ih =>
    rw [c2TagReads_cons, List.length_append, List.length_map, ih (i + 1)]
    rfl

/-- **The summed bound**: per-candidate bounds add up to a bound on the account. -/
theorem c2TagReads_length_le_sum (i : Nat) (outs : List C2Outcome)
    (h : ∀ out ∈ outs, out.reads.length ≤ out.readBound) :
    (c2TagReads i outs).length ≤ (outs.map C2Outcome.readBound).sum := by
  induction outs generalizing i with
  | nil => exact Nat.le_refl 0
  | cons out rest ih =>
    rw [c2TagReads_cons, List.length_append, List.length_map]
    exact Nat.add_le_add (h out List.mem_cons_self)
      (ih (i + 1) (fun o ho => h o (List.mem_cons_of_mem _ ho)))

/-- **Adjacency carried through the tagging**: if every outcome's own account has the guarded value event directly
after its positive decision, so has the tagged account, with the candidate's tag on both events. -/
theorem c2TagReads_pi_adjacent (i : Nat) (outs : List C2Outcome) (n m : Nat) (x : Cell) (v : Parity)
    (hadj : ∀ out ∈ outs, C2Read.pi m x v ∈ out.reads →
      ∃ pre post : List C2Read, out.reads = pre ++ [C2Read.piDom m x true, C2Read.pi m x v] ++ post)
    (h : (n, C2Read.pi m x v) ∈ c2TagReads i outs) :
    ∃ pre' post' : List (Nat × C2Read),
      c2TagReads i outs = pre' ++ [(n, C2Read.piDom m x true), (n, C2Read.pi m x v)] ++ post' := by
  induction outs generalizing i with
  | nil => exact absurd h List.not_mem_nil
  | cons out rest ih =>
    rw [c2TagReads_cons] at h ⊢
    rcases List.mem_append.mp h with hh | ht
    · obtain ⟨a, ha, hae⟩ := List.mem_map.mp hh
      have h1 : i = n := congrArg Prod.fst hae
      have h2 : a = C2Read.pi m x v := congrArg Prod.snd hae
      rw [h2] at ha
      rw [h1]
      obtain ⟨pre, post, hpp⟩ := hadj out List.mem_cons_self ha
      refine ⟨pre.map (fun e => (n, e)), post.map (fun e => (n, e)) ++ c2TagReads (n + 1) rest, ?_⟩
      rw [← h1, hpp, List.map_append, List.map_append, List.append_assoc]
      rfl
    · obtain ⟨pre', post', hpp⟩ := ih (i + 1) (fun o ho => hadj o (List.mem_cons_of_mem _ ho)) ht
      refine ⟨out.reads.map (fun e => (i, e)) ++ pre', post', ?_⟩
      rw [hpp, List.append_assoc pre', List.append_assoc (out.reads.map (fun e => (i, e)) ++ pre'),
        List.append_assoc (out.reads.map (fun e => (i, e)))]

/-! ## The account of the population (item 3) -/

/-- The wrapper's account is within the reviewed per-candidate bound of its own outcome. -/
theorem c2Compare_reads_length_le_bound (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) :
    (c2Compare R obs F fuel).reads.length ≤ (c2Compare R obs F fuel).readBound := by
  cases hout : c2Compare R obs F fuel with
  | observationIncomplete _ _ => exact Nat.le_refl 0
  | firstIncomplete _ _ _ => exact Nat.le_refl 0
  | secondIncomplete _ _ _ _ _ => exact Nat.le_refl 0
  | fossilsIncomplete _ _ _ _ _ _ _ => exact Nat.le_refl 0
  | accepted obs' F' r₁ F₁ r₂ sites rs pi ev =>
    obtain ⟨_, _, ⟨_, rotors, _, _, hev⟩, _, _⟩ := c2Compare_accepted_spec R obs F fuel hout
    show ev.reads.length ≤ (traceCountOne r₁).length + (traceCountOne r₂).length + 2 * pi.length
    rw [hev]
    exact c2Core_reads_length_le (c2ReadsOf R) rotors F r₁ F₁ r₂ pi
  | rejected obs' F' r₁ F₁ r₂ sites rs pi ev =>
    obtain ⟨_, _, ⟨_, rotors, _, _, hev⟩, _, _⟩ := c2Compare_rejected_spec R obs F fuel hout
    show ev.reads.length ≤ (traceCountOne r₁).length + (traceCountOne r₂).length + 2 * pi.length
    rw [hev]
    exact c2Core_reads_length_le (c2ReadsOf R) rotors F r₁ F₁ r₂ pi

/-- **Every recorded answer of the wrapper's account is R's own pointwise read** (the reviewed `c2Core_reads_agrees`
on the record's own reads `c2ReadsOf R`; the incomplete outcomes read nothing). -/
theorem c2Compare_reads_agrees (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) :
    ∀ e ∈ (c2Compare R obs F fuel).reads, e.AgreesWith (c2ReadsOf R) := by
  intro e he
  rcases c2Compare_reads_cases R obs F fuel with h0 | ⟨_, rotors, _, r₁, F₁, r₂, _, _, pi, _, _, hr⟩
  · rw [h0] at he
    exact absurd he List.not_mem_nil
  · rw [hr] at he
    exact c2Core_reads_agrees (c2ReadsOf R) rotors F r₁ F₁ r₂ pi e he

/-- Every tagged read of the population is a read of the outcome at its tag. -/
theorem c2Population_reads_mem (R : StoredArcState) (obs : Observation) (fuel : Nat) (n : Nat) (e : C2Read)
    (h : (n, e) ∈ (c2Population R obs fuel).reads) :
    ∃ hn : n < (c2Population R obs fuel).outcomes.length, e ∈ ((c2Population R obs fuel).outcomes[n]'hn).reads := by
  obtain ⟨m, hm, hnm, he⟩ := (mem_c2TagReads 0 (c2Population R obs fuel).outcomes n e).mp h
  rw [Nat.zero_add] at hnm
  rw [hnm]
  exact ⟨hm, he⟩

/-- **Generated-domain membership in the population account**: a read tagged n is a read of the n-th generated
candidate's comparison, inside the generated finite domain of that candidate's complete geometry. -/
theorem c2Population_reads_mem_dom (R : StoredArcState) (obs : Observation) (fuel : Nat) (n : Nat) (e : C2Read)
    (h : (n, e) ∈ (c2Population R obs fuel).reads) :
    ∃ hn : n < (blankReplay obs.state.positives).candidates.length,
      ∃ (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side))
        (rs : List TableSiteReceipt) (pi : List Cell),
        tableFossilPipeline (tableOfSnapshot ((blankReplay obs.state.positives).candidates[n]'hn).2) fuel =
          .complete r₁ F₁ r₂ sites rs pi ∧
        ((∃ k x b, e = .f0 k x b ∧ x ∈ traceCountOne r₁) ∨ (∃ k x b, e = .f1 k x b ∧ x ∈ traceCountOne r₂) ∨
          (∃ k x b, e = .piDom k x b ∧ x ∈ pi) ∨ (∃ k x v, e = .pi k x v ∧ x ∈ pi)) := by
  obtain ⟨hn, he⟩ := c2Population_reads_mem R obs fuel n e h
  have hc : obs.IsComplete := ((mem_c2Population_outcomes R obs fuel _).mp (List.getElem_mem hn)).1
  have hn' : n < (blankReplay obs.state.positives).candidates.length := by
    rw [← c2Population_outcomes_length R obs fuel hc]
    exact hn
  rw [c2Population_outcomes_getElem R obs fuel hc n hn'] at he
  exact ⟨hn', c2Compare_reads_mem R obs _ fuel e he⟩

/-- **Every recorded answer of the population account is R's own pointwise read** (through the reused boundary
`c2ReadsOf`; no other read shape, oracle or supplied answer occurs). -/
theorem c2Population_reads_agrees (R : StoredArcState) (obs : Observation) (fuel : Nat) (n : Nat) (e : C2Read)
    (h : (n, e) ∈ (c2Population R obs fuel).reads) : e.AgreesWith (c2ReadsOf R) := by
  obtain ⟨hn, he⟩ := c2Population_reads_mem R obs fuel n e h
  obtain ⟨_, c, _, hceq⟩ := (mem_c2Population_outcomes R obs fuel _).mp (List.getElem_mem hn)
  rw [hceq] at he
  exact c2Compare_reads_agrees R obs _ fuel e he

/-- **π values only inside R's own domain, in the population account**, with the stored value. -/
theorem c2Population_reads_pi_in_dom (R : StoredArcState) (obs : Observation) (fuel : Nat) (n m : Nat) (x : Cell)
    (v : Parity) (h : (n, C2Read.pi m x v) ∈ (c2Population R obs fuel).reads) :
    R.erase.PiDom x ∧ ∃ hx : R.erase.PiDom x, R.π ⟨x, hx⟩ = v := by
  obtain ⟨hn, he⟩ := c2Population_reads_mem R obs fuel n _ h
  obtain ⟨_, c, _, hceq⟩ := (mem_c2Population_outcomes R obs fuel _).mp (List.getElem_mem hn)
  rw [hceq] at he
  exact c2Compare_pi_in_dom R obs _ fuel m x v he

/-- **The order inside the candidate's own account**: a guarded value read tagged n sits, in the n-th outcome's
account, directly after its own positive decision. -/
theorem c2Population_reads_pi_adjacent (R : StoredArcState) (obs : Observation) (fuel : Nat) (n m : Nat) (x : Cell)
    (v : Parity) (h : (n, C2Read.pi m x v) ∈ (c2Population R obs fuel).reads) :
    ∃ hn : n < (c2Population R obs fuel).outcomes.length, ∃ pre post : List C2Read,
      ((c2Population R obs fuel).outcomes[n]'hn).reads = pre ++ [C2Read.piDom m x true, C2Read.pi m x v] ++ post := by
  obtain ⟨hn, he⟩ := c2Population_reads_mem R obs fuel n _ h
  obtain ⟨_, c, _, hceq⟩ := (mem_c2Population_outcomes R obs fuel _).mp (List.getElem_mem hn)
  refine ⟨hn, ?_⟩
  rw [hceq] at he ⊢
  exact c2Compare_pi_adjacent R obs _ fuel m x v he

/-- **The order in the whole tagged account**: a guarded value read sits directly after its own positive decision,
both tagged with the same candidate position. -/
theorem c2Population_reads_pi_adjacent_tagged (R : StoredArcState) (obs : Observation) (fuel : Nat) (n m : Nat)
    (x : Cell) (v : Parity) (h : (n, C2Read.pi m x v) ∈ (c2Population R obs fuel).reads) :
    ∃ pre' post' : List (Nat × C2Read),
      (c2Population R obs fuel).reads = pre' ++ [(n, C2Read.piDom m x true), (n, C2Read.pi m x v)] ++ post' :=
  c2TagReads_pi_adjacent 0 _ n m x v (fun out hout hpi => by
    obtain ⟨_, c, _, hceq⟩ := (mem_c2Population_outcomes R obs fuel out).mp hout
    rw [hceq] at hpi ⊢
    exact c2Compare_pi_adjacent R obs _ fuel m x v hpi) h

/-- **The finite bound of the population account**: the sum of the reviewed per-candidate bounds. -/
theorem c2Population_reads_length_le (R : StoredArcState) (obs : Observation) (fuel : Nat) :
    (c2Population R obs fuel).reads.length ≤ (c2Population R obs fuel).readBound :=
  c2TagReads_length_le_sum 0 _ (fun out hout => by
    obtain ⟨_, c, _, hceq⟩ := (mem_c2Population_outcomes R obs fuel out).mp hout
    rw [hceq]
    exact c2Compare_reads_length_le_bound R obs _ fuel)

/-- **The account is the ordered concatenation of the actual comparison accounts**: on a completed observation, the
tagged account of the comparisons of the generated candidates, in order (empty accounts included). -/
theorem c2Population_reads_concat (R : StoredArcState) (obs : Observation) (fuel : Nat) (hc : obs.IsComplete) :
    (c2Population R obs fuel).reads =
        c2TagReads 0 ((blankReplay obs.state.positives).candidates.map
          (fun c => c2Compare R obs (tableOfSnapshot c.2) fuel)) ∧
      (c2Population R obs fuel).reads.map Prod.snd =
        ((blankReplay obs.state.positives).candidates.map
          (fun c => c2Compare R obs (tableOfSnapshot c.2) fuel)).flatMap C2Outcome.reads := by
  cases obs with
  | exhausted s => exact False.elim hc
  | completed s rotors qs =>
    have e := c2Population_outcomes_of_completed R s rotors qs fuel
    refine ⟨?_, ?_⟩
    · show c2TagReads 0 (c2Population R (.completed s rotors qs) fuel).outcomes = _
      rw [e]
      rfl
    · show (c2TagReads 0 (c2Population R (.completed s rotors qs) fuel).outcomes).map Prod.snd = _
      rw [e, c2TagReads_map_snd]
      rfl

/-! ## The public composition (items 2 and 3) -/

/-- **The public external transcript is exactly the one observer transcript**: replay, geometry and comparison add no
question. -/
theorem c2Survey_transcript (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (c2Survey R o ov fuel).transcript = (observation R o ov fuel).transcript :=
  c2Population_transcript R (observation R o ov fuel) fuel

/-- The public composition's observation is the observer's one execution. -/
theorem c2Survey_observation (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (c2Survey R o ov fuel).observation = observation R o ov fuel :=
  c2Population_observation R (observation R o ov fuel) fuel

/-- A pending exploration gives the explicit incomplete population, retaining the captured exploration state. -/
theorem c2Survey_of_pending (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue ≠ []) :
    c2Survey R o ov fuel = .observationIncomplete (exploration R ov fuel) := by
  show c2Population R (observation R o ov fuel) fuel = _
  rw [observation_of_pending R o ov fuel hc]
  rfl

/-- A completed exploration gives the assembled population of the captured observation. -/
theorem c2Survey_of_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    c2Survey R o ov fuel = .assembled (observation R o ov fuel) (c2Receipts R (observation R o ov fuel) fuel) := by
  show c2Population R (observation R o ov fuel) fuel = _
  rw [observation_of_complete R o ov fuel hc]
  rfl

/-! ## Footprint determinism, derived in the commission's order (item 3) -/

/-- **The explicit dependent transport**: equal domain lists give heterogeneously equal candidate lists (the two lists
live in types indexed by the two domains). -/
theorem c2_candidates_heq {A B : List Cell} (hAB : A = B) : HEq (blankReplay A).candidates (blankReplay B).candidates := by
  subst hAB
  exact HEq.rfl

/-- (1) Equal observations, from agreement on the first execution's external transcript. -/
theorem c2Survey_det_observation (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    observation R o' ov' fuel = observation R o ov fuel :=
  observation_det R o o' ov ov' fuel h

/-- (2) Equal positive lists, from (1): the positive list is read off the captured state of each observation. -/
theorem c2Survey_det_positives (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (exploration R ov' fuel).positives = (exploration R ov fuel).positives :=
  (observation_positives_state R o' ov' fuel).symm.trans
    ((congrArg (fun ob : Observation => ob.state.positives) (c2Survey_det_observation R o o' ov ov' fuel h)).trans
      (observation_positives_state R o ov fuel))

/-- (3) Equal replay candidates, from (2), with the dependent transport explicit (`HEq`). -/
theorem c2Survey_det_candidates (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    HEq (blankReplay (exploration R ov' fuel).positives).candidates
      (blankReplay (exploration R ov fuel).positives).candidates :=
  c2_candidates_heq (c2Survey_det_positives R o o' ov ov' fuel h)

/-- (3') The non-dependent companion of (3): equal candidate times and decoded tables, in order. -/
theorem c2Survey_det_candidates_data (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (blankReplay (exploration R ov' fuel).positives).candidates.map (fun c => (c.1, tableOfSnapshot c.2)) =
      (blankReplay (exploration R ov fuel).positives).candidates.map (fun c => (c.1, tableOfSnapshot c.2)) :=
  congrArg (fun E : List Cell => (blankReplay E).candidates.map (fun c => (c.1, tableOfSnapshot c.2)))
    (c2Survey_det_positives R o o' ov ov' fuel h)

/-- (4) Equal comparison outcomes, from (1): the outcomes are a function of the captured observation and the fuel. -/
theorem c2Survey_det_outcomes (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (c2Survey R o' ov' fuel).outcomes = (c2Survey R o ov fuel).outcomes :=
  congrArg (fun ob : Observation => (c2Population R ob fuel).outcomes) (c2Survey_det_observation R o o' ov ov' fuel h)

/-- (5) Equal readiness, from (1) (readiness is not a function of the outcomes alone: the exhausted gate is the
constructor of the population). -/
theorem c2Survey_det_ready (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (c2Survey R o' ov' fuel).ready = (c2Survey R o ov fuel).ready :=
  congrArg (fun ob : Observation => (c2Population R ob fuel).ready) (c2Survey_det_observation R o o' ov ov' fuel h)

/-- (6) Equal accepted positions, from (4). -/
theorem c2Survey_det_acceptedPositions (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (c2Survey R o' ov' fuel).acceptedPositions = (c2Survey R o ov fuel).acceptedPositions :=
  congrArg (c2AcceptedPositions 0) (c2Survey_det_outcomes R o o' ov ov' fuel h)

/-- (7) Equal stored-read accounts, from (4). -/
theorem c2Survey_det_reads (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (c2Survey R o' ov' fuel).reads = (c2Survey R o ov fuel).reads :=
  congrArg (c2TagReads 0) (c2Survey_det_outcomes R o o' ov ov' fuel h)

/-- The whole public population is the same, from (1). -/
theorem c2Survey_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    c2Survey R o' ov' fuel = c2Survey R o ov fuel :=
  congrArg (fun ob : Observation => c2Population R ob fuel) (c2Survey_det_observation R o o' ov ov' fuel h)

/-- **Whole-population footprint determinism, derived in the commission's order** from agreement on the first
execution's external transcript ALONE, for the same R: (1) equal observations; (2) hence equal positive lists; (3)
hence equal replay candidates, with the dependent transport explicit (`HEq`) and its non-dependent data (times and
decoded tables); (4) equal comparison outcomes, from (1); (5) equal readiness, from (1); (6) equal accepted
positions and (7) equal stored-read accounts, from (4). No intermediate equality is assumed. -/
theorem c2Survey_det_chain (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    observation R o' ov' fuel = observation R o ov fuel ∧
      (exploration R ov' fuel).positives = (exploration R ov fuel).positives ∧
      (HEq (blankReplay (exploration R ov' fuel).positives).candidates
          (blankReplay (exploration R ov fuel).positives).candidates ∧
        (blankReplay (exploration R ov' fuel).positives).candidates.map (fun c => (c.1, tableOfSnapshot c.2)) =
          (blankReplay (exploration R ov fuel).positives).candidates.map (fun c => (c.1, tableOfSnapshot c.2))) ∧
      (c2Survey R o' ov' fuel).outcomes = (c2Survey R o ov fuel).outcomes ∧
      (c2Survey R o' ov' fuel).ready = (c2Survey R o ov fuel).ready ∧
      (c2Survey R o' ov' fuel).acceptedPositions = (c2Survey R o ov fuel).acceptedPositions ∧
      (c2Survey R o' ov' fuel).reads = (c2Survey R o ov fuel).reads := by
  have h₁ : observation R o' ov' fuel = observation R o ov fuel := observation_det R o o' ov ov' fuel h
  have h₂ : (exploration R ov' fuel).positives = (exploration R ov fuel).positives :=
    (observation_positives_state R o' ov' fuel).symm.trans
      ((congrArg (fun ob : Observation => ob.state.positives) h₁).trans (observation_positives_state R o ov fuel))
  have h₃ := c2_candidates_heq h₂
  have h₃' := congrArg (fun E : List Cell => (blankReplay E).candidates.map (fun c => (c.1, tableOfSnapshot c.2))) h₂
  have h₄ : (c2Survey R o' ov' fuel).outcomes = (c2Survey R o ov fuel).outcomes :=
    congrArg (fun ob : Observation => (c2Population R ob fuel).outcomes) h₁
  have h₅ : (c2Survey R o' ov' fuel).ready = (c2Survey R o ov fuel).ready :=
    congrArg (fun ob : Observation => (c2Population R ob fuel).ready) h₁
  have h₆ : (c2Survey R o' ov' fuel).acceptedPositions = (c2Survey R o ov fuel).acceptedPositions :=
    congrArg (c2AcceptedPositions 0) h₄
  have h₇ : (c2Survey R o' ov' fuel).reads = (c2Survey R o ov fuel).reads := congrArg (c2TagReads 0) h₄
  exact ⟨h₁, h₂, ⟨h₃, h₃'⟩, h₄, h₅, h₆, h₇⟩

end TurmiteLean.Parity
