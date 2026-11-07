import TurmiteLean.Parity.ExplorationInvariants
import TurmiteLean.Parity.TracingQueries

/-!
# Finite lawful observations: the reviewed exploration extended by finite rotor observations

Items 1 and 2 of the finite-observations commission, with footprint determinism. Everything in this module holds for
ARBITRARY inputs: any stored record `R`, any restricted rotor oracle `o`, any restricted visitedness oracle `ov`
(consistent with an actual return or not) and any fuel. No authenticity, completeness or termination is claimed here.

**Interface.** The observer `observation R o ov fuel` has exactly four operational inputs: the stored record `R`, its
restricted rotor oracle `o : {c : Cell // ¬ R.Material c} → Rotor`, its restricted visitedness oracle
`ov : {u : Cell // ¬ R.erase.NDom u} → Bool`, and a public fuel used solely to totalise the reviewed exploration. No
start field, return index, semantic presentation, bounding box, certificate, correctness proof, parity answer or
history-dependent budget enters it.

**The two branches.** The observer first runs the UNCHANGED `exploration R ov fuel`. On exhaustion (work still pending
when the fuel runs out) it retains the captured state and its visitedness transcript and asks no rotor question
(`observation_of_pending`, `observation_rotorQuestions_of_pending`). On completion (an empty queue) it takes the actual positive
list E = `(exploration R ov fuel).positives` and samples the T_i rotor lookup at each cell of E, in E's own order
(`rotorSample`): inside `R.Material` the rotor is recovered from the record and no external question is asked; outside
it `o` is asked ONCE, on its own subtype domain, and the question records the answer used (`rotorLookupQ`, whose value
is the existing `StoredArcState.rotorLookup` and whose questions are those of the reviewed `lookupTileQ`). The finite
rotor sampling needs no budget: it is bounded by |E| structurally (`observation_rotorQuestions_le`).

**The combined transcript** (`Observation.transcript`) is the captured exploration transcript, bridged to the reviewed
query language by `VisQuestion.toQuery` (the existing `Query.vis` constructor; order, answers, lawfulness and agreement
preserved), followed ONLY on completion by the rotor questions actually made on E. The existing `Query` type is reused
unchanged.

**Accounting and determinism**, for arbitrary inputs: every visitedness question lies outside the original dom(N) and
every rotor question outside the original material; every recorded answer is the answer actually used; no cell is
asked twice within either question type; at most |E| additional rotor questions; the completed observation, its
transcript included, is stable under larger fuel; and a second oracle pair agreeing with the first execution's combined
transcript alone produces the same observation (`observation_det`). Its proof first derives equal explorations from the
visitedness part of the agreement, hence the same completion status and the same E, and only then compares the rotor
samples on that E: the two sampling domains are derived equal, never assumed.

**Classical content.** Blankness appears only in the correctness theorems of `ObservationCorrectness.lean`; no oracle
answer is replaced by a blank inference in the observer. The only pointwise classical DOMAIN decisions of the
definitions are the two tests `R.erase.NDom u` (inside the reviewed `visitedLookupQ`) and `R.Material x` (inside
`rotorLookupQ`, the only definition under an `open Classical in`; three theorem statements use the same scoped opening
to write the filter `decide (¬ R.Material x)`), Prop-valued tests decided by `Classical.propDecidable`;
the membership test `y ∈ s.discovered`, the completion test `queue = []` and the Boolean answers are decidable and
computable. The stored reads are the reviewed record functions: the stored N on dom(N) and, on the material, the
reviewed recovery `StoredArcState.materialRotor`, whose own classical content (the tests on the record's arc
propositions in `recoverTile` and the classical choice of a registered corner in `tileFrom`) is documented in
`StoredArcs.lean`. This is a mathematical operational model: it does not resolve U1 (an executable representation of
the record with decidable membership).
-/

namespace TurmiteLean.Parity

/-! ## The bridge from `VisQuestion` to the reviewed query language -/

/-- A visitedness question of the exploration as a reviewed `Query`: the existing `vis` constructor, with the same cell
and the same answer. -/
def VisQuestion.toQuery (q : VisQuestion) : Query := .vis q.cell q.answer

/-- The bridge preserves lawfulness: both propositions are `¬ R.erase.NDom q.cell`. -/
theorem VisQuestion.toQuery_lawful (R : StoredArcState) (q : VisQuestion) : q.toQuery.Lawful R ↔ q.Lawful R :=
  Iff.rfl

/-- The bridge preserves agreement: both propositions say that the visitedness oracle returns the recorded answer at the
recorded cell; the rotor oracle is not consulted. -/
theorem VisQuestion.toQuery_agreesWith (R : StoredArcState) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (q : VisQuestion) :
    q.toQuery.AgreesWith R o' ov' ↔ q.AgreesWith R ov' :=
  Iff.rfl

/-- The exploration's transcript in the reviewed query language, in the same order. -/
def ExploreState.queries (s : ExploreState) : List Query := s.transcript.map VisQuestion.toQuery

/-- Order and answers are preserved: the query list is the transcript, question by question, as `Query.vis` with the
same cell and answer. -/
theorem ExploreState.queries_eq (s : ExploreState) :
    s.queries = s.transcript.map (fun v => Query.vis v.cell v.answer) :=
  rfl

/-- One query per external visitedness question. -/
theorem ExploreState.queries_length (s : ExploreState) : s.queries.length = s.externalQuestions :=
  List.length_map VisQuestion.toQuery

/-- The query list consists exactly of the bridged questions of the transcript. -/
theorem ExploreState.mem_queries (s : ExploreState) (q : Query) :
    q ∈ s.queries ↔ ∃ v ∈ s.transcript, q = v.toQuery := by
  show q ∈ s.transcript.map VisQuestion.toQuery ↔ _
  rw [List.mem_map]
  constructor
  · intro h
    obtain ⟨v, hv, e⟩ := h
    exact ⟨v, hv, e.symm⟩
  · intro h
    obtain ⟨v, hv, e⟩ := h
    exact ⟨v, hv, e.symm⟩

/-! ## Cells of reviewed queries (new projections; the `Query` type is unchanged) -/

/-- The cell of a reviewed query, of either kind. -/
def Query.cell : Query → Cell
  | .rotor x _ => x
  | .vis u _ => u

/-- The cell of a visitedness question; `none` for a rotor question. -/
def Query.visCell : Query → Option Cell
  | .rotor _ _ => none
  | .vis u _ => some u

/-- The cell of a rotor question; `none` for a visitedness question. -/
def Query.rotorCell : Query → Option Cell
  | .rotor x _ => some x
  | .vis _ _ => none

/-- The bridged questions keep their cells as visitedness cells, in order. -/
theorem VisQuestion.map_toQuery_visCells (l : List VisQuestion) :
    (l.map VisQuestion.toQuery).filterMap Query.visCell = l.map VisQuestion.cell := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    show v.cell :: (l.map VisQuestion.toQuery).filterMap Query.visCell = v.cell :: l.map VisQuestion.cell
    rw [ih]

/-- The bridged questions contain no rotor question. -/
theorem VisQuestion.map_toQuery_rotorCells (l : List VisQuestion) :
    (l.map VisQuestion.toQuery).filterMap Query.rotorCell = [] := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    show (l.map VisQuestion.toQuery).filterMap Query.rotorCell = []
    exact ih

/-- The visitedness cells of the query list are the transcript's cells, in order. -/
theorem ExploreState.queries_visCells (s : ExploreState) :
    s.queries.filterMap Query.visCell = s.transcript.map VisQuestion.cell :=
  VisQuestion.map_toQuery_visCells s.transcript

/-- The query list of an exploration contains no rotor question. -/
theorem ExploreState.queries_rotorCells (s : ExploreState) : s.queries.filterMap Query.rotorCell = [] :=
  VisQuestion.map_toQuery_rotorCells s.transcript

/-! ## The instrumented T_i rotor lookup -/

open Classical in
/-- **The instrumented T_i rotor lookup.** On `R.Material` the rotor recovered from the record (`materialRotor`), with
no external question; outside it the restricted rotor oracle on its own subtype domain, with ONE rotor question
recording the answer used. The domain test is the classical pointwise decision of `StoredArcState.rotorLookup` itself;
the questions are those of the reviewed `lookupTileQ` (`rotorLookupQ_snd`). -/
noncomputable def rotorLookupQ (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) :
    Rotor × List Query :=
  if h : R.Material x then (R.materialRotor x h, []) else (o ⟨x, h⟩, [.rotor x (o ⟨x, h⟩)])

/-- The stored branch: the recovered rotor and no question. -/
theorem rotorLookupQ_stored (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (h : R.Material x) : rotorLookupQ R o x = (R.materialRotor x h, []) :=
  dite_eq_left h

/-- The external branch: the oracle's answer and one question recording it. -/
theorem rotorLookupQ_external (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (h : ¬ R.Material x) : rotorLookupQ R o x = (o ⟨x, h⟩, [.rotor x (o ⟨x, h⟩)]) :=
  dite_eq_right h

/-- **The timestamp.** The value of the instrumented lookup is exactly the existing T_i lookup
`StoredArcState.rotorLookup`. -/
theorem rotorLookupQ_fst (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) :
    (rotorLookupQ R o x).1 = R.rotorLookup o x := by
  by_cases h : R.Material x
  · rw [rotorLookupQ_stored R o x h, R.rotorLookup_material o x h]
  · rw [rotorLookupQ_external R o x h, R.rotorLookup_oracle o x h]

/-- The questions are those of the reviewed instrumentation `lookupTileQ`. -/
theorem rotorLookupQ_snd (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) :
    (rotorLookupQ R o x).2 = (lookupTileQ R o x).2 := by
  by_cases h : R.Material x
  · rw [rotorLookupQ_stored R o x h, lookupTileQ_material R o x h]
  · rw [rotorLookupQ_external R o x h, lookupTileQ_oracle R o x h]

/-- A cell of the material needs no external rotor question. -/
theorem rotorLookupQ_material (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (h : R.Material x) : (rotorLookupQ R o x).2 = [] := by
  rw [rotorLookupQ_stored R o x h]

/-- A cell outside the material is asked once. -/
theorem rotorLookupQ_oracle (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (h : ¬ R.Material x) : (rotorLookupQ R o x).2 = [.rotor x (o ⟨x, h⟩)] := by
  rw [rotorLookupQ_external R o x h]

/-- Every emitted question is a lawful rotor question at the cell looked up, carrying the value used. -/
theorem rotorLookupQ_event (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) (q : Query)
    (hq : q ∈ (rotorLookupQ R o x).2) : q.Lawful R ∧ q = .rotor x (rotorLookupQ R o x).1 := by
  by_cases h : R.Material x
  · rw [rotorLookupQ_material R o x h] at hq
    exact absurd hq List.not_mem_nil
  · rw [rotorLookupQ_oracle R o x h] at hq
    rw [List.mem_singleton.mp hq, rotorLookupQ_external R o x h]
    exact ⟨h, rfl⟩

/-- At most one external question per lookup. -/
theorem rotorLookupQ_length (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) :
    (rotorLookupQ R o x).2.length ≤ 1 := by
  rw [rotorLookupQ_snd R o x]
  exact lookupTileQ_length R o x

/-- **Footprint determinism of one lookup.** A second rotor oracle that agrees with the recorded question, if there is
one, gives the same value and the same question list; nothing is required elsewhere. -/
theorem rotorLookupQ_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (x : Cell)
    (h : ∀ q ∈ (rotorLookupQ R o x).2, q.AgreesWith R o' ov') : rotorLookupQ R o' x = rotorLookupQ R o x := by
  by_cases hm : R.Material x
  · rw [rotorLookupQ_stored R o' x hm, rotorLookupQ_stored R o x hm]
  · have hq : (Query.rotor x (o ⟨x, hm⟩)).AgreesWith R o' ov' :=
      h _ (by rw [rotorLookupQ_oracle R o x hm]; exact List.mem_singleton.mpr rfl)
    have e : o' ⟨x, hm⟩ = o ⟨x, hm⟩ := hq hm
    rw [rotorLookupQ_external R o' x hm, rotorLookupQ_external R o x hm, e]

/-! ## The rotor sample over a cell list, in the list's own order -/

/-- **The rotor sample** of a list of cells, in the list's own order: for each cell, the pair (cell, value of the T_i
rotor lookup), and the questions the lookups asked. -/
noncomputable def rotorSample (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) :
    List Cell → List (Cell × Rotor) × List Query
  | [] => ([], [])
  | x :: xs =>
    ((x, (rotorLookupQ R o x).1) :: (rotorSample R o xs).1, (rotorLookupQ R o x).2 ++ (rotorSample R o xs).2)

theorem rotorSample_nil (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) :
    rotorSample R o [] = ([], []) := rfl

theorem rotorSample_cons (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (xs : List Cell) :
    rotorSample R o (x :: xs) =
      ((x, (rotorLookupQ R o x).1) :: (rotorSample R o xs).1, (rotorLookupQ R o x).2 ++ (rotorSample R o xs).2) :=
  rfl

/-- Every rotor value of the list, stored or external: the T_i rotor lookup at each cell, in order. -/
theorem rotorSample_fst (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (L : List Cell) :
    (rotorSample R o L).1 = L.map (fun x => (x, R.rotorLookup o x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [rotorSample_cons, List.map_cons, rotorLookupQ_fst, ih]

/-- One rotor value per cell. -/
theorem rotorSample_fst_length (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (L : List Cell) :
    (rotorSample R o L).1.length = L.length := by
  rw [rotorSample_fst, List.length_map]

/-- The questions of the sample are exactly the rotor questions at the cells of the list outside the material, each
carrying the oracle's answer. -/
theorem mem_rotorSample_snd (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (L : List Cell)
    (q : Query) : q ∈ (rotorSample R o L).2 ↔ ∃ x ∈ L, ∃ h : ¬ R.Material x, q = .rotor x (o ⟨x, h⟩) := by
  induction L with
  | nil =>
    constructor
    · intro hq
      exact absurd hq List.not_mem_nil
    · intro hq
      obtain ⟨x, hx, _⟩ := hq
      exact absurd hx List.not_mem_nil
  | cons y ys ih =>
    rw [rotorSample_cons]
    show q ∈ (rotorLookupQ R o y).2 ++ (rotorSample R o ys).2 ↔ _
    rw [List.mem_append, ih]
    constructor
    · intro hq
      rcases hq with hq | hq
      · by_cases hm : R.Material y
        · rw [rotorLookupQ_material R o y hm] at hq
          exact absurd hq List.not_mem_nil
        · rw [rotorLookupQ_oracle R o y hm] at hq
          exact ⟨y, List.mem_cons_self, hm, List.mem_singleton.mp hq⟩
      · obtain ⟨x, hx, h, e⟩ := hq
        exact ⟨x, List.mem_cons_of_mem y hx, h, e⟩
    · intro hq
      obtain ⟨x, hx, h, e⟩ := hq
      rcases List.mem_cons.mp hx with hxy | hx'
      · left
        rw [← hxy, rotorLookupQ_oracle R o x h]
        exact List.mem_singleton.mpr e
      · right
        exact ⟨x, hx', h, e⟩

/-- Every question of the sample is lawful: outside the original material. -/
theorem rotorSample_lawful (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (L : List Cell) :
    ∀ q ∈ (rotorSample R o L).2, q.Lawful R := by
  intro q hq
  obtain ⟨x, _, h, e⟩ := (mem_rotorSample_snd R o L q).mp hq
  rw [e]
  exact h

/-- Every recorded answer is the value used: it is the T_i rotor lookup, recorded among the sampled values. -/
theorem rotorSample_answers (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (L : List Cell)
    (x : Cell) (r : Rotor) (hq : Query.rotor x r ∈ (rotorSample R o L).2) :
    (x, r) ∈ (rotorSample R o L).1 ∧ r = R.rotorLookup o x := by
  obtain ⟨y, hy, h, e⟩ := (mem_rotorSample_snd R o L _).mp hq
  have hxy : x = y := (Query.rotor.inj e).1
  have hr : r = o ⟨y, h⟩ := (Query.rotor.inj e).2
  have hrl : r = R.rotorLookup o x := by
    rw [hr, hxy, R.rotorLookup_oracle o y h]
  refine ⟨?_, hrl⟩
  rw [rotorSample_fst, hrl, hxy]
  exact List.mem_map.mpr ⟨y, hy, rfl⟩

/-- At most one external question per cell of the list. -/
theorem rotorSample_snd_length_le (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (L : List Cell) : (rotorSample R o L).2.length ≤ L.length := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [rotorSample_cons]
    show ((rotorLookupQ R o x).2 ++ (rotorSample R o xs).2).length ≤ (x :: xs).length
    rw [List.length_append, List.length_cons]
    have := rotorLookupQ_length R o x
    omega

open Classical in
/-- The cells asked are exactly the cells of the list outside the material, in the list's order. -/
theorem rotorSample_snd_cells (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (L : List Cell) :
    (rotorSample R o L).2.map Query.cell = L.filter (fun x => decide (¬ R.Material x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [rotorSample_cons]
    show ((rotorLookupQ R o x).2 ++ (rotorSample R o xs).2).map Query.cell = _
    rw [List.map_append, ih]
    by_cases hm : R.Material x
    · rw [List.filter_cons_of_neg (p := fun x => decide (¬ R.Material x)) (fun h => of_decide_eq_true h hm), rotorLookupQ_material R o x hm]
      exact List.nil_append _
    · rw [List.filter_cons_of_pos (p := fun x => decide (¬ R.Material x)) (decide_eq_true hm), rotorLookupQ_oracle R o x hm]
      rfl

open Classical in
/-- The same through the rotor-question projection. -/
theorem rotorSample_rotorCells (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (L : List Cell) :
    (rotorSample R o L).2.filterMap Query.rotorCell = L.filter (fun x => decide (¬ R.Material x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [rotorSample_cons]
    show ((rotorLookupQ R o x).2 ++ (rotorSample R o xs).2).filterMap Query.rotorCell = _
    rw [List.filterMap_append, ih]
    by_cases hm : R.Material x
    · rw [List.filter_cons_of_neg (p := fun x => decide (¬ R.Material x)) (fun h => of_decide_eq_true h hm), rotorLookupQ_material R o x hm]
      exact List.nil_append _
    · rw [List.filter_cons_of_pos (p := fun x => decide (¬ R.Material x)) (decide_eq_true hm), rotorLookupQ_oracle R o x hm]
      rfl

/-- **No cell asked twice**: over a duplicate-free list, the asked cells are duplicate-free. -/
theorem rotorSample_cells_nodup (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (L : List Cell)
    (hL : L.Nodup) : ((rotorSample R o L).2.map Query.cell).Nodup := by
  rw [rotorSample_snd_cells]
  exact hL.sublist List.filter_sublist

/-- The sample asks no visitedness question. -/
theorem rotorSample_visCells (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (L : List Cell) :
    (rotorSample R o L).2.filterMap Query.visCell = [] := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [rotorSample_cons]
    show ((rotorLookupQ R o x).2 ++ (rotorSample R o xs).2).filterMap Query.visCell = []
    rw [List.filterMap_append, ih]
    by_cases hm : R.Material x
    · rw [rotorLookupQ_material R o x hm]
      rfl
    · rw [rotorLookupQ_oracle R o x hm]
      rfl

/-- Only rotor questions. -/
theorem rotorSample_only_rotor (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (L : List Cell) :
    ∀ q ∈ (rotorSample R o L).2, q.visCell = none := by
  intro q hq
  obtain ⟨x, _, h, e⟩ := (mem_rotorSample_snd R o L q).mp hq
  rw [e]
  rfl

/-- **Footprint determinism of the sample.** On the SAME list, a second rotor oracle agreeing with the recorded
questions gives the same values and questions. -/
theorem rotorSample_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (L : List Cell)
    (h : ∀ q ∈ (rotorSample R o L).2, q.AgreesWith R o' ov') : rotorSample R o' L = rotorSample R o L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have h' : ∀ q ∈ (rotorLookupQ R o x).2 ++ (rotorSample R o xs).2, q.AgreesWith R o' ov' := h
    rw [rotorSample_cons, rotorSample_cons,
      rotorLookupQ_det R o o' ov' x (fun q hq => h' q (List.mem_append_left _ hq)),
      ih (fun q hq => h' q (List.mem_append_right _ hq))]

/-! ## The observation and the observer -/

/-- An observation: `exhausted s` when the fuel ran out with work pending (the captured exploration state, with its
visitedness transcript, and nothing else), or `completed s rotors rotorQuestions` when the exploration completed (its
state, the T_i rotor values on E and the rotor questions actually made on E). -/
inductive Observation where
  | exhausted (s : ExploreState)
  | completed (s : ExploreState) (rotors : List (Cell × Rotor)) (rotorQuestions : List Query)

/-- The captured exploration state. -/
def Observation.state : Observation → ExploreState
  | .exhausted s => s
  | .completed s _ _ => s

/-- The rotor values read on E (stored and external); none on exhaustion. -/
def Observation.rotors : Observation → List (Cell × Rotor)
  | .exhausted _ => []
  | .completed _ rs _ => rs

/-- The rotor questions actually made; none on exhaustion. -/
def Observation.rotorQuestions : Observation → List Query
  | .exhausted _ => []
  | .completed _ _ qs => qs

/-- **The combined transcript**: the captured exploration transcript as reviewed queries, followed, only on
completion, by the rotor questions actually made on E. -/
def Observation.transcript : Observation → List Query
  | .exhausted s => s.queries
  | .completed s _ qs => s.queries ++ qs

/-- Completion of the observation. -/
def Observation.IsComplete : Observation → Prop
  | .exhausted _ => False
  | .completed _ _ _ => True

/-- **The observer.** Its only inputs are `R`, `o`, `ov` and a public fuel. It runs the unchanged exploration; on
exhaustion it retains the captured state and asks no rotor question; on completion it samples the T_i rotor lookup at
each cell of E = `(exploration R ov fuel).positives`, in E's own order, asking `o` only outside `R.Material`. -/
noncomputable def observation (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) : Observation :=
  if (exploration R ov fuel).queue = [] then
    .completed (exploration R ov fuel) (rotorSample R o (exploration R ov fuel).positives).1
      (rotorSample R o (exploration R ov fuel).positives).2
  else .exhausted (exploration R ov fuel)

/-! ## The explicit branches -/

/-- The completion branch. -/
theorem observation_of_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    observation R o ov fuel =
      .completed (exploration R ov fuel) (rotorSample R o (exploration R ov fuel).positives).1
        (rotorSample R o (exploration R ov fuel).positives).2 :=
  ite_eq_left hc

/-- The exhaustion branch: the captured state and nothing else. -/
theorem observation_of_pending (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue ≠ []) :
    observation R o ov fuel = .exhausted (exploration R ov fuel) :=
  ite_eq_right hc

/-- The captured state is the unchanged exploration, in both branches. -/
theorem observation_state (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (observation R o ov fuel).state = exploration R ov fuel := by
  by_cases hc : (exploration R ov fuel).queue = []
  · exact (congrArg Observation.state (observation_of_complete R o ov fuel hc)).trans rfl
  · exact (congrArg Observation.state (observation_of_pending R o ov fuel hc)).trans rfl

/-- The observation is complete exactly when the exploration's queue is empty. -/
theorem observation_isComplete_iff (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (observation R o ov fuel).IsComplete ↔ (exploration R ov fuel).queue = [] := by
  by_cases hc : (exploration R ov fuel).queue = []
  · rw [observation_of_complete R o ov fuel hc]
    exact ⟨fun _ => hc, fun _ => trivial⟩
  · rw [observation_of_pending R o ov fuel hc]
    exact ⟨fun h => False.elim h, fun h => absurd h hc⟩

/-- Completion of the observation is the existence of the exploration's finished answer. -/
theorem observation_isComplete_iff_completedOutput (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (observation R o ov fuel).IsComplete ↔ ∃ out, completedOutput R ov fuel = some out :=
  (observation_isComplete_iff R o ov fuel).trans (completedOutput_some_iff R ov fuel).symm

/-- On completion, the combined transcript is the exploration's, then the rotor questions made on E. -/
theorem observation_transcript_of_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    (observation R o ov fuel).transcript =
      (exploration R ov fuel).queries ++ (rotorSample R o (exploration R ov fuel).positives).2 :=
  (congrArg Observation.transcript (observation_of_complete R o ov fuel hc)).trans rfl

/-- On exhaustion, the combined transcript is the captured exploration transcript alone. -/
theorem observation_transcript_of_pending (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue ≠ []) :
    (observation R o ov fuel).transcript = (exploration R ov fuel).queries :=
  (congrArg Observation.transcript (observation_of_pending R o ov fuel hc)).trans rfl

/-- On completion, the rotor questions are those of the sample on E. -/
theorem observation_rotorQuestions_of_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    (observation R o ov fuel).rotorQuestions = (rotorSample R o (exploration R ov fuel).positives).2 :=
  (congrArg Observation.rotorQuestions (observation_of_complete R o ov fuel hc)).trans rfl

/-- **Exhaustion makes no rotor question.** -/
theorem observation_rotorQuestions_of_pending (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue ≠ []) :
    (observation R o ov fuel).rotorQuestions = [] :=
  (congrArg Observation.rotorQuestions (observation_of_pending R o ov fuel hc)).trans rfl

/-- On completion, the rotor values are those of the sample on E. -/
theorem observation_rotors_of_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    (observation R o ov fuel).rotors = (rotorSample R o (exploration R ov fuel).positives).1 :=
  (congrArg Observation.rotors (observation_of_complete R o ov fuel hc)).trans rfl

/-- On exhaustion, no rotor value is read. -/
theorem observation_rotors_of_pending (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue ≠ []) :
    (observation R o ov fuel).rotors = [] :=
  (congrArg Observation.rotors (observation_of_pending R o ov fuel hc)).trans rfl

/-- In both branches: the exploration's queries, then the rotor questions (none on exhaustion). -/
theorem observation_transcript_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (observation R o ov fuel).transcript = (exploration R ov fuel).queries ++ (observation R o ov fuel).rotorQuestions := by
  by_cases hc : (exploration R ov fuel).queue = []
  · rw [observation_transcript_of_complete R o ov fuel hc, observation_rotorQuestions_of_complete R o ov fuel hc]
  · rw [observation_transcript_of_pending R o ov fuel hc, observation_rotorQuestions_of_pending R o ov fuel hc,
      List.append_nil]

/-- Every query of the exploration is in the combined transcript. -/
theorem observation_queries_mem (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (q : Query)
    (hq : q ∈ (exploration R ov fuel).queries) : q ∈ (observation R o ov fuel).transcript := by
  rw [observation_transcript_eq]
  exact List.mem_append_left _ hq

/-- The rotor questions: only on completion, and exactly one at each cell of E outside the material, carrying the
oracle's answer. -/
theorem mem_observation_rotorQuestions (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (q : Query) :
    q ∈ (observation R o ov fuel).rotorQuestions ↔ (exploration R ov fuel).queue = [] ∧
      ∃ x ∈ (exploration R ov fuel).positives, ∃ h : ¬ R.Material x, q = .rotor x (o ⟨x, h⟩) := by
  by_cases hc : (exploration R ov fuel).queue = []
  · rw [observation_rotorQuestions_of_complete R o ov fuel hc, mem_rotorSample_snd]
    exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩
  · rw [observation_rotorQuestions_of_pending R o ov fuel hc]
    exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 hc⟩

/-- Membership in the combined transcript: a bridged visitedness question of the exploration, or a rotor question. -/
theorem mem_observation_transcript (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (q : Query) :
    q ∈ (observation R o ov fuel).transcript ↔
      (∃ v ∈ (exploration R ov fuel).transcript, q = v.toQuery) ∨ q ∈ (observation R o ov fuel).rotorQuestions := by
  rw [observation_transcript_eq, List.mem_append, ExploreState.mem_queries]

open Classical in
/-- **In a fixed order, once at each cell of E outside the material**: on completion the cells of the rotor questions
are exactly E's cells outside `R.Material`, in E's order. -/
theorem observation_rotorQuestions_cells (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    (observation R o ov fuel).rotorQuestions.map Query.cell =
      (exploration R ov fuel).positives.filter (fun x => decide (¬ R.Material x)) := by
  rw [observation_rotorQuestions_of_complete R o ov fuel hc, rotorSample_snd_cells]

/-! ## Lawfulness and the answers used -/

/-- **Every recorded question is lawful** for the original record. -/
theorem observation_transcript_lawful (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    ∀ q ∈ (observation R o ov fuel).transcript, q.Lawful R := by
  intro q hq
  rcases (mem_observation_transcript R o ov fuel q).mp hq with ⟨v, hv, e⟩ | hr
  · rw [e]
    exact (VisQuestion.toQuery_lawful R v).mpr (exploration_transcript_lawful R ov fuel v hv).1
  · obtain ⟨_, x, _, h, e⟩ := (mem_observation_rotorQuestions R o ov fuel q).mp hr
    rw [e]
    exact h

/-- **Every visitedness question lies outside the original dom(N).** -/
theorem observation_vis_lawful (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (u : Cell) (b : Bool)
    (h : Query.vis u b ∈ (observation R o ov fuel).transcript) : ¬ R.erase.NDom u :=
  observation_transcript_lawful R o ov fuel _ h

/-- **Every rotor question lies outside the original material.** -/
theorem observation_rotor_lawful (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (x : Cell) (r : Rotor)
    (h : Query.rotor x r ∈ (observation R o ov fuel).transcript) : ¬ R.Material x :=
  observation_transcript_lawful R o ov fuel _ h

/-- **The recorded visitedness answers are the answers used**: a captured answer of the exploration, which is the T_i
lookup. -/
theorem observation_vis_answer (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (u : Cell) (b : Bool)
    (h : Query.vis u b ∈ (observation R o ov fuel).transcript) :
    (u, b) ∈ (exploration R ov fuel).processed ∧ b = visitedLookup R.erase ov u := by
  rcases (mem_observation_transcript R o ov fuel _).mp h with ⟨v, hv, e⟩ | hr
  · have e' : Query.vis u b = Query.vis v.cell v.answer := e
    have hu : u = v.cell := (Query.vis.inj e').1
    have hb : b = v.answer := (Query.vis.inj e').2
    obtain ⟨_, hans, hproc⟩ := exploration_transcript_lawful R ov fuel v hv
    rw [hu, hb]
    exact ⟨hproc, hans⟩
  · obtain ⟨_, x, _, _, e⟩ := (mem_observation_rotorQuestions R o ov fuel _).mp hr
    cases e

/-- **The recorded rotor answers are the answers used**: the question is at a cell of E, its answer is the T_i rotor
lookup there, recorded among the observation's rotor values. -/
theorem observation_rotor_answer (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (x : Cell) (r : Rotor)
    (h : Query.rotor x r ∈ (observation R o ov fuel).transcript) :
    x ∈ (exploration R ov fuel).positives ∧ (x, r) ∈ (observation R o ov fuel).rotors ∧ r = R.rotorLookup o x := by
  rcases (mem_observation_transcript R o ov fuel _).mp h with ⟨v, _, e⟩ | hr
  · have e' : Query.rotor x r = Query.vis v.cell v.answer := e
    cases e'
  · obtain ⟨hc, y, hy, hm, e⟩ := (mem_observation_rotorQuestions R o ov fuel _).mp hr
    have hmem : Query.rotor x r ∈ (rotorSample R o (exploration R ov fuel).positives).2 :=
      (mem_rotorSample_snd R o _ _).mpr ⟨y, hy, hm, e⟩
    obtain ⟨hpair, hval⟩ := rotorSample_answers R o _ x r hmem
    have hxy : x = y := (Query.rotor.inj e).1
    refine ⟨by rw [hxy]; exact hy, ?_, hval⟩
    rw [observation_rotors_of_complete R o ov fuel hc]
    exact hpair

/-- **The transcript carries the answers of the oracles that produced it.** -/
theorem observation_transcript_agrees (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o ov := by
  intro q hq
  rcases (mem_observation_transcript R o ov fuel q).mp hq with ⟨v, hv, e⟩ | hr
  · rw [e]
    apply (VisQuestion.toQuery_agreesWith R o ov v).mpr
    intro hd
    obtain ⟨_, hans, _⟩ := exploration_transcript_lawful R ov fuel v hv
    rw [hans, visitedLookup_oracle R.erase ov v.cell hd]
  · obtain ⟨_, x, _, h, e⟩ := (mem_observation_rotorQuestions R o ov fuel q).mp hr
    rw [e]
    intro _
    rfl

/-! ## No cell asked twice within either question type; the counts -/

/-- The rotor questions contribute no visitedness cell. -/
theorem observation_rotorQuestions_visCells (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (observation R o ov fuel).rotorQuestions.filterMap Query.visCell = [] := by
  by_cases hc : (exploration R ov fuel).queue = []
  · rw [observation_rotorQuestions_of_complete R o ov fuel hc]
    exact rotorSample_visCells R o _
  · rw [observation_rotorQuestions_of_pending R o ov fuel hc]
    rfl

/-- The visitedness cells of the combined transcript are exactly the exploration transcript's cells, in order. -/
theorem observation_visCells_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (observation R o ov fuel).transcript.filterMap Query.visCell =
      (exploration R ov fuel).transcript.map VisQuestion.cell := by
  rw [observation_transcript_eq, List.filterMap_append, ExploreState.queries_visCells,
    observation_rotorQuestions_visCells R o ov fuel, List.append_nil]

/-- **No cell receives two visitedness questions.** -/
theorem observation_visCells_nodup (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    ((observation R o ov fuel).transcript.filterMap Query.visCell).Nodup := by
  rw [observation_visCells_eq]
  exact exploration_transcript_cells_nodup R ov fuel

/-- **No cell receives two rotor questions.** -/
theorem observation_rotorCells_nodup (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    ((observation R o ov fuel).transcript.filterMap Query.rotorCell).Nodup := by
  rw [observation_transcript_eq, List.filterMap_append, ExploreState.queries_rotorCells, List.nil_append]
  by_cases hc : (exploration R ov fuel).queue = []
  · rw [observation_rotorQuestions_of_complete R o ov fuel hc, rotorSample_rotorCells]
    exact (exploration_positives_nodup R ov fuel).sublist List.filter_sublist
  · rw [observation_rotorQuestions_of_pending R o ov fuel hc]
    exact List.nodup_nil

/-- **At most |E| additional rotor questions.** -/
theorem observation_rotorQuestions_le (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (observation R o ov fuel).rotorQuestions.length ≤ (exploration R ov fuel).positives.length := by
  by_cases hc : (exploration R ov fuel).queue = []
  · rw [observation_rotorQuestions_of_complete R o ov fuel hc]
    exact rotorSample_snd_length_le R o _
  · rw [observation_rotorQuestions_of_pending R o ov fuel hc]
    exact Nat.zero_le _

/-- On completion every cell of E is looked up once (the material ones from the record): |E| rotor values. -/
theorem observation_rotors_length_of_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    (observation R o ov fuel).rotors.length = (exploration R ov fuel).positives.length := by
  rw [observation_rotors_of_complete R o ov fuel hc, rotorSample_fst_length]

/-- On completion the rotor values are the T_i rotor lookup on E, in E's order. -/
theorem observation_rotors_eq_of_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    (observation R o ov fuel).rotors = (exploration R ov fuel).positives.map (fun x => (x, R.rotorLookup o x)) := by
  rw [observation_rotors_of_complete R o ov fuel hc, rotorSample_fst]

/-- External rotor questions are at most the rotor values read (stored reads are not questions). -/
theorem observation_rotorQuestions_le_rotors (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (observation R o ov fuel).rotorQuestions.length ≤ (observation R o ov fuel).rotors.length := by
  by_cases hc : (exploration R ov fuel).queue = []
  · rw [observation_rotorQuestions_of_complete R o ov fuel hc, observation_rotors_of_complete R o ov fuel hc,
      rotorSample_fst_length]
    exact rotorSample_snd_length_le R o _
  · rw [observation_rotorQuestions_of_pending R o ov fuel hc]
    exact Nat.zero_le _

/-- **The count of external events**: the exploration's external questions plus the rotor questions. -/
theorem observation_transcript_length (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (observation R o ov fuel).transcript.length =
      (exploration R ov fuel).externalQuestions + (observation R o ov fuel).rotorQuestions.length := by
  rw [observation_transcript_eq, List.length_append, ExploreState.queries_length]

/-! ## Stability under larger fuel -/

/-- **Stability.** Once the exploration completes, larger fuel gives the same observation: the same state, rotor
values and combined transcript. -/
theorem observation_stable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat) (hc : (exploration R ov n).queue = []) (m : Nat)
    (h : n ≤ m) : observation R o ov m = observation R o ov n := by
  have he := exploration_stable R ov n hc m h
  rw [observation_of_complete R o ov m (by rw [he]; exact hc), observation_of_complete R o ov n hc, he]

/-- Stability of the combined transcript. -/
theorem observation_transcript_stable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat) (hc : (exploration R ov n).queue = []) (m : Nat)
    (h : n ≤ m) : (observation R o ov m).transcript = (observation R o ov n).transcript := by
  rw [observation_stable R o ov n hc m h]

/-- **Any two completing fuels give the same observation**, through their maximum. -/
theorem observation_complete_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n m : Nat) (hn : (exploration R ov n).queue = [])
    (hm : (exploration R ov m).queue = []) : observation R o ov m = observation R o ov n :=
  (observation_stable R o ov m hm (max n m) (Nat.le_max_right n m)).symm.trans
    (observation_stable R o ov n hn (max n m) (Nat.le_max_left n m))

/-! ## Footprint determinism -/

/-- **Transfer of agreement** under pointwise equal oracle functions on the same domains. -/
theorem Query.agreesWith_of_eq (R : StoredArcState) (o₁ o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₁ ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (ho : ∀ c, o₁ c = o₂ c) (hov : ∀ u, ov₁ u = ov₂ u)
    (q : Query) : q.AgreesWith R o₁ ov₁ → q.AgreesWith R o₂ ov₂ := by
  cases q with
  | rotor x r =>
    intro h hx
    rw [← ho ⟨x, hx⟩]
    exact h hx
  | vis u b =>
    intro h hu
    rw [← hov ⟨u, hu⟩]
    exact h hu

/-- The visitedness part of an agreement with the combined transcript: agreement with the exploration's transcript. -/
theorem observation_agree_vis (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    ∀ v ∈ (exploration R ov fuel).transcript, v.AgreesWith R ov' := by
  intro v hv
  exact (VisQuestion.toQuery_agreesWith R o' ov' v).mp
    (h v.toQuery (observation_queries_mem R o ov fuel _ ((ExploreState.mem_queries _ _).mpr ⟨v, hv, rfl⟩)))

/-- The rotor part of an agreement with the combined transcript, on completion: agreement with the sample on E. -/
theorem observation_agree_rotor (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (hc : (exploration R ov fuel).queue = [])
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    ∀ q ∈ (rotorSample R o (exploration R ov fuel).positives).2, q.AgreesWith R o' ov' := by
  intro q hq
  apply h
  rw [observation_transcript_of_complete R o ov fuel hc]
  exact List.mem_append_right _ hq

/-- **Footprint determinism of the observer**, from agreement on the first execution's combined transcript ALONE.
Proof order: (i) the visitedness part of the agreement gives equal explorations (`exploration_det`), hence the same
completion status and the same E; (ii) only then, on that same E, the rotor part gives equal rotor samples
(`rotorSample_det`); (iii) the branch equations. The two sampling domains are derived equal, never assumed. -/
theorem observation_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    observation R o' ov' fuel = observation R o ov fuel := by
  have hE : exploration R ov' fuel = exploration R ov fuel :=
    exploration_det R ov ov' fuel (observation_agree_vis R o ov fuel o' ov' h)
  by_cases hc : (exploration R ov fuel).queue = []
  · have hS : rotorSample R o' (exploration R ov fuel).positives = rotorSample R o (exploration R ov fuel).positives :=
      rotorSample_det R o o' ov' _ (observation_agree_rotor R o ov fuel o' ov' hc h)
    rw [observation_of_complete R o' ov' fuel (by rw [hE]; exact hc), observation_of_complete R o ov fuel hc, hE, hS]
  · rw [observation_of_pending R o' ov' fuel (by rw [hE]; exact hc), observation_of_pending R o ov fuel hc, hE]

/-- Footprint determinism of the combined transcript. -/
theorem observation_transcript_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (observation R o' ov' fuel).transcript = (observation R o ov fuel).transcript := by
  rw [observation_det R o o' ov ov' fuel h]

/-- Footprint determinism of the captured state. -/
theorem observation_state_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (observation R o' ov' fuel).state = (observation R o ov fuel).state := by
  rw [observation_det R o o' ov ov' fuel h]

end TurmiteLean.Parity
