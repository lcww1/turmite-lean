import TurmiteLean.Parity.Lookups

/-!
# Lawful visited-set exploration: the operational model

Items 1 and 2 of the lawful-exploration commission: the explorer of §2.3 of the finite-reduction audit, as a
deterministic, fuelled, first-in-first-out traversal from the origin.

**Interface.** The explorer's ONLY inputs are the stored record `R`, its restricted visitedness oracle
`ov : {u : Cell // ¬ R.erase.NDom u} → Bool` and a public fuel, a natural number used solely to totalise the
traversal. It receives no start field, return index, actual visited set, list presentation, bounding box,
history-dependent budget, certificate, parity answer or correctness proof.

**Timestamp.** Every visitedness value is exactly the existing T_i lookup `visitedLookup R.erase ov`
(`visitedLookupQ_fst`): inside `R.erase.NDom` the stored N is read and no external question is emitted
(`visitedLookupQ_stored`, `visitedLookupQ_stored_noQuestion`); outside it `ov` is asked on its own subtype domain
and ONE question, carrying the answer used, is emitted (`visitedLookupQ_oracle`, `visitedLookupQ_event`). There is
no forced-visited branch and no T_{i+2} adapter: those carry the wrong timestamp for this task. A `VisQuestion` has
exactly two fields, a cell and a Boolean answer, so no transcript contains a rotor question or a parity input.

**Traversal.** `exploreStep` processes the head of the queue; a cell is marked discovered when it is enqueued, so
it is processed at most once; the neighbours are considered in the fixed order north, east, south, west
(`neighbours4`) and are expanded only after a true answer. The state retains the pending queue, the discovered
cells, the processed cells with their captured answers (E = `positives`, F = `negatives`) and the chronological
transcript of external questions. `explore` charges one fuel unit per processed cell; its zero-fuel and empty-queue
branches are explicit, and an empty queue is absorbing (`explore_of_complete`). Completion is an empty queue;
`completedOutput` returns E, F and the transcript only on completion and `none` when the fuel ran out with work
pending, so an exhausted prefix never claims to be complete.

**Classical content.** The domain test `R.erase.NDom u` is decided classically, exactly as in `visitedLookup`
itself; `open Classical` is scoped to `visitedLookupQ` alone, so it is the only classical decision in these
definitions: no semantic search and no classical choice of a finished answer replaces the traversal. This is a
mathematical operational model. It does not resolve U1 (an executable representation of the record with
decidable membership), and it uses no blank-walk replay and no M2 interpretation.
-/

namespace TurmiteLean.Parity

/-! ## The external question and the instrumented T_i lookup -/

/-- One external visitedness question: the cell asked and the Boolean answer actually used. The type has no rotor
constructor and no parity field. -/
structure VisQuestion where
  cell : Cell
  answer : Bool

/-- A question is lawful when its cell lies outside the stored dom(N) of R, the domain of the restricted
visitedness oracle. -/
def VisQuestion.Lawful (R : StoredArcState) (q : VisQuestion) : Prop := ¬ R.erase.NDom q.cell

/-- A visitedness oracle agrees with a recorded question when it gives the recorded answer at the recorded cell. -/
def VisQuestion.AgreesWith (R : StoredArcState) (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (q : VisQuestion) :
    Prop :=
  ∀ h : ¬ R.erase.NDom q.cell, ov' ⟨q.cell, h⟩ = q.answer

open Classical in
/-- **The instrumented T_i visitedness lookup.** Inside `R.erase.NDom` the stored N, with no external question;
outside it the restricted oracle on its own subtype domain, with ONE question recording the answer used. The
domain test is the classical pointwise decision of `visitedLookup` itself. -/
noncomputable def visitedLookupQ (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : Cell) :
    Bool × List VisQuestion :=
  if h : R.erase.NDom u then (R.erase.N ⟨u, h⟩, []) else (ov ⟨u, h⟩, [⟨u, ov ⟨u, h⟩⟩])

/-- The stored branch: the stored N and no question. -/
theorem visitedLookupQ_stored (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : Cell)
    (h : R.erase.NDom u) : visitedLookupQ R ov u = (R.erase.N ⟨u, h⟩, []) :=
  dite_eq_left h

/-- The oracle branch: the oracle's answer and one question recording it. -/
theorem visitedLookupQ_oracle (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : Cell)
    (h : ¬ R.erase.NDom u) : visitedLookupQ R ov u = (ov ⟨u, h⟩, [⟨u, ov ⟨u, h⟩⟩]) :=
  dite_eq_right h

/-- **The timestamp.** The value of the instrumented lookup is exactly the existing T_i lookup
`visitedLookup R.erase ov`. -/
theorem visitedLookupQ_fst (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : Cell) :
    (visitedLookupQ R ov u).1 = visitedLookup R.erase ov u := by
  by_cases h : R.erase.NDom u
  · rw [visitedLookupQ_stored R ov u h, visitedLookup_stored R.erase ov u h]
  · rw [visitedLookupQ_oracle R ov u h, visitedLookup_oracle R.erase ov u h]

/-- A stored read emits no external question. -/
theorem visitedLookupQ_stored_noQuestion (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (u : Cell) (h : R.erase.NDom u) : (visitedLookupQ R ov u).2 = [] := by
  rw [visitedLookupQ_stored R ov u h]

/-- Every emitted question is a lawful visitedness question at the cell looked up, carrying the value used. -/
theorem visitedLookupQ_event (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : Cell)
    (q : VisQuestion) (hq : q ∈ (visitedLookupQ R ov u).2) :
    q.cell = u ∧ q.Lawful R ∧ q.answer = visitedLookup R.erase ov u := by
  by_cases h : R.erase.NDom u
  · rw [visitedLookupQ_stored R ov u h] at hq
    exact absurd hq List.not_mem_nil
  · rw [visitedLookupQ_oracle R ov u h] at hq
    rw [List.mem_singleton.mp hq]
    exact ⟨rfl, h, (visitedLookup_oracle R.erase ov u h).symm⟩

/-- At most one external question per lookup. -/
theorem visitedLookupQ_length (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : Cell) :
    (visitedLookupQ R ov u).2.length ≤ 1 := by
  by_cases h : R.erase.NDom u
  · rw [visitedLookupQ_stored R ov u h]
    exact Nat.zero_le 1
  · rw [visitedLookupQ_oracle R ov u h]
    exact Nat.le_refl 1

/-- **Footprint determinism of one lookup.** A second oracle that agrees with the recorded question, if there is
one, gives the same value and the same question list; nothing is required elsewhere. -/
theorem visitedLookupQ_det (R : StoredArcState) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : Cell)
    (h : ∀ q ∈ (visitedLookupQ R ov u).2, q.AgreesWith R ov') :
    visitedLookupQ R ov' u = visitedLookupQ R ov u := by
  by_cases hd : R.erase.NDom u
  · rw [visitedLookupQ_stored R ov' u hd, visitedLookupQ_stored R ov u hd]
  · have hq : (⟨u, ov ⟨u, hd⟩⟩ : VisQuestion) ∈ (visitedLookupQ R ov u).2 := by
      rw [visitedLookupQ_oracle R ov u hd]
      exact List.mem_singleton.mpr rfl
    have e : ov' ⟨u, hd⟩ = ov ⟨u, hd⟩ := h _ hq hd
    rw [visitedLookupQ_oracle R ov' u hd, visitedLookupQ_oracle R ov u hd, e]

/-! ## The fuelled first-in-first-out exploration -/

/-- The four neighbours of a cell, in the fixed documented order north, east, south, west. -/
def neighbours4 (x : Cell) : List Cell :=
  [neighbour x .north, neighbour x .east, neighbour x .south, neighbour x .west]

/-- A cell is among the four neighbours exactly when it is the neighbour through some side. -/
theorem mem_neighbours4 (x y : Cell) : y ∈ neighbours4 x ↔ ∃ d : Side, y = neighbour x d := by
  show y ∈ [neighbour x .north, neighbour x .east, neighbour x .south, neighbour x .west] ↔ _
  rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨.north, h⟩
    · exact ⟨.east, h⟩
    · exact ⟨.south, h⟩
    · exact ⟨.west, h⟩
  · rintro ⟨d, rfl⟩
    cases d
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- Four neighbours. -/
theorem neighbours4_length (x : Cell) : (neighbours4 x).length = 4 := rfl

/-- Four neighbours per entry. -/
theorem flatMap_neighbours4_length (L : List Cell) : (L.flatMap neighbours4).length = 4 * L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, List.length_append, ih, neighbours4_length, List.length_cons]
    omega

/-- The exploration state. `queue`: the pending cells, first in first out (the head is processed next);
`discovered`: every cell ever enqueued, in enqueue order (a cell is discovered when it is enqueued); `processed`:
the processed cells with their captured answers, in processing order; `transcript`: the external visitedness
questions, in chronological order. -/
structure ExploreState where
  queue : List Cell
  discovered : List Cell
  processed : List (Cell × Bool)
  transcript : List VisQuestion

/-- The start: the origin pending and discovered, nothing processed, no question asked. -/
def ExploreState.init : ExploreState := ⟨[(0, 0)], [(0, 0)], [], []⟩

/-- E: the processed cells whose captured answer is true, in processing order. -/
def ExploreState.positives (s : ExploreState) : List Cell := (s.processed.filter (fun p => p.2)).map Prod.fst

/-- F: the processed cells whose captured answer is false (the negative frontier), in processing order. -/
def ExploreState.negatives (s : ExploreState) : List Cell := (s.processed.filter (fun p => !p.2)).map Prod.fst

/-- The number of pointwise visitedness lookups performed (stored reads and external questions together). -/
def ExploreState.lookups (s : ExploreState) : Nat := s.processed.length

/-- The number of external visitedness questions among them. -/
def ExploreState.externalQuestions (s : ExploreState) : Nat := s.transcript.length

/-- Completion: the queue is empty. -/
def ExploreState.Complete (s : ExploreState) : Prop := s.queue = []

/-- Completion is the empty queue, literally. -/
theorem ExploreState.complete_iff (s : ExploreState) : s.Complete ↔ s.queue = [] := Iff.rfl

/-- Enqueue one cell: appended to the queue and marked discovered at the same moment. -/
def ExploreState.enqueue (s : ExploreState) (y : Cell) : ExploreState :=
  { s with queue := s.queue ++ [y], discovered := s.discovered ++ [y] }

/-- Enqueue, in list order, the cells not yet discovered (a cell already discovered is skipped). -/
def enqueueNew (s : ExploreState) : List Cell → ExploreState
  | [] => s
  | y :: ys => if y ∈ s.discovered then enqueueNew s ys else enqueueNew (s.enqueue y) ys

/-- Record the processing of the head `u` (with `rest` the remainder of the queue) under the lookup result `a`:
the answer is captured and the questions are appended to the transcript. -/
def ExploreState.afterLookup (s : ExploreState) (u : Cell) (rest : List Cell) (a : Bool × List VisQuestion) :
    ExploreState :=
  { queue := rest, discovered := s.discovered, processed := s.processed ++ [(u, a.1)],
    transcript := s.transcript ++ a.2 }

/-- The step at the head `u` under the lookup result `a`: record it, and expand the four neighbours only after a
true answer. -/
def ExploreState.stepWith (s : ExploreState) (u : Cell) (rest : List Cell) (a : Bool × List VisQuestion) :
    ExploreState :=
  if a.1 then enqueueNew (s.afterLookup u rest a) (neighbours4 u) else s.afterLookup u rest a

/-- One step: nothing happens on an empty queue; otherwise the head is answered by `visitedLookupQ`. -/
noncomputable def exploreStep (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (s : ExploreState) : ExploreState :=
  match s.queue with
  | [] => s
  | u :: rest => s.stepWith u rest (visitedLookupQ R ov u)

/-- The fuelled run: one fuel unit per processed cell; zero fuel stops it, and so does an empty queue. -/
noncomputable def explore (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    Nat → ExploreState → ExploreState
  | 0, s => s
  | n + 1, s =>
    match s.queue with
    | [] => s
    | _ :: _ => explore R ov n (exploreStep R ov s)

/-- The exploration from the origin with the given public fuel. -/
noncomputable def exploration (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    ExploreState :=
  explore R ov fuel ExploreState.init

/-- The finished answer, read off the traversal only: E, F and the transcript when the queue is empty, and `none`
when the fuel ran out with work pending. -/
noncomputable def completedOutput (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) : Option (List Cell × List Cell × List VisQuestion) :=
  if (exploration R ov fuel).queue = [] then
    some ((exploration R ov fuel).positives, (exploration R ov fuel).negatives, (exploration R ov fuel).transcript)
  else none

/-! ## The basic equations -/

/-- An empty list enqueues nothing. -/
theorem enqueueNew_nil (s : ExploreState) : enqueueNew s [] = s := rfl

/-- A discovered cell is skipped. -/
theorem enqueueNew_cons_mem (s : ExploreState) (y : Cell) (ys : List Cell) (h : y ∈ s.discovered) :
    enqueueNew s (y :: ys) = enqueueNew s ys :=
  ite_eq_left h

/-- A new cell is enqueued and discovered at once. -/
theorem enqueueNew_cons_new (s : ExploreState) (y : Cell) (ys : List Cell) (h : y ∉ s.discovered) :
    enqueueNew s (y :: ys) = enqueueNew (s.enqueue y) ys :=
  ite_eq_right h

/-- After a true answer the neighbours are expanded. -/
theorem stepWith_true (s : ExploreState) (u : Cell) (rest : List Cell) (a : Bool × List VisQuestion)
    (ha : a.1 = true) : s.stepWith u rest a = enqueueNew (s.afterLookup u rest a) (neighbours4 u) :=
  ite_eq_left ha

/-- After a false answer nothing is expanded. -/
theorem stepWith_false (s : ExploreState) (u : Cell) (rest : List Cell) (a : Bool × List VisQuestion)
    (ha : a.1 = false) : s.stepWith u rest a = s.afterLookup u rest a :=
  ite_eq_right (fun h => Bool.false_ne_true (ha.symm.trans h))

/-- The empty-queue branch of the step. -/
theorem exploreStep_empty (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (s : ExploreState)
    (h : s.queue = []) : exploreStep R ov s = s := by
  obtain ⟨q, d, p, t⟩ := s
  change q = [] at h
  subst h
  rfl

/-- The step at a nonempty queue: its head is answered by the instrumented lookup. -/
theorem exploreStep_cons (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (s : ExploreState)
    (u : Cell) (rest : List Cell) (h : s.queue = u :: rest) :
    exploreStep R ov s = s.stepWith u rest (visitedLookupQ R ov u) := by
  obtain ⟨q, d, p, t⟩ := s
  change q = u :: rest at h
  subst h
  rfl

/-- The zero-fuel branch. -/
theorem explore_zero (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (s : ExploreState) :
    explore R ov 0 s = s := rfl

/-- The empty-queue branch: no fuel is charged and nothing changes. -/
theorem explore_succ_empty (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat)
    (s : ExploreState) (h : s.queue = []) : explore R ov (n + 1) s = s := by
  obtain ⟨q, d, p, t⟩ := s
  change q = [] at h
  subst h
  rfl

/-- The working branch: one fuel unit, one step. -/
theorem explore_succ_cons (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat)
    (s : ExploreState) (u : Cell) (rest : List Cell) (h : s.queue = u :: rest) :
    explore R ov (n + 1) s = explore R ov n (exploreStep R ov s) := by
  obtain ⟨q, d, p, t⟩ := s
  change q = u :: rest at h
  subst h
  rfl

/-- An empty queue is absorbing: any further fuel leaves the state unchanged. -/
theorem explore_of_complete (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (s : ExploreState)
    (h : s.queue = []) (n : Nat) : explore R ov n s = s := by
  cases n with
  | zero => rfl
  | succ n => exact explore_succ_empty R ov n s h

/-- Fuel composes. -/
theorem explore_add (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n k : Nat)
    (s : ExploreState) : explore R ov (n + k) s = explore R ov k (explore R ov n s) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ n ih =>
    rw [Nat.add_right_comm n 1 k]
    cases hq : s.queue with
    | nil =>
      rw [explore_succ_empty R ov (n + k) s hq, explore_succ_empty R ov n s hq, explore_of_complete R ov s hq k]
    | cons u rest =>
      rw [explore_succ_cons R ov (n + k) s u rest hq, explore_succ_cons R ov n s u rest hq]
      exact ih (exploreStep R ov s)

/-- Zero fuel leaves the start untouched. -/
theorem exploration_zero (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    exploration R ov 0 = ExploreState.init := rfl

/-- On completion the finished answer is E, F and the transcript. -/
theorem completedOutput_of_complete (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (h : (exploration R ov fuel).queue = []) :
    completedOutput R ov fuel =
      some ((exploration R ov fuel).positives, (exploration R ov fuel).negatives, (exploration R ov fuel).transcript) :=
  ite_eq_left h

/-- An exhausted prefix with pending work returns `none`: it never claims to be complete. -/
theorem completedOutput_of_pending (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (h : (exploration R ov fuel).queue ≠ []) : completedOutput R ov fuel = none :=
  ite_eq_right h

/-- A finished answer exists exactly on completion. -/
theorem completedOutput_some_iff (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (∃ out, completedOutput R ov fuel = some out) ↔ (exploration R ov fuel).queue = [] := by
  constructor
  · rintro ⟨out, hout⟩
    apply Classical.byContradiction
    intro h
    rw [completedOutput_of_pending R ov fuel h] at hout
    cases hout
  · intro h
    exact ⟨_, completedOutput_of_complete R ov fuel h⟩

end TurmiteLean.Parity
