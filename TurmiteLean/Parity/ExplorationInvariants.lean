import TurmiteLean.Parity.Exploration

/-!
# Lawful visited-set exploration: execution invariants, question accounting and footprint determinism

Item 3 and the first part of item 5 of the lawful-exploration commission. Everything here holds for ARBITRARY inputs: any stored record `R`,
any restricted visitedness oracle `ov` (consistent with an actual return or not) and any fuel. No authenticity,
completeness or termination is claimed.

* `ExploreInv`, preserved by every step (`exploreInv_step`) and hence by every run (`exploration_inv`): the
  discovered cells are the processed cells followed by the queue (first in first out), without duplicates; every
  captured answer is the T_i lookup `visitedLookup R.erase ov`; the transcript IS the list of the lookups made
  outside dom(N), with the answers used, in processing order — an equation about the state actually produced,
  exhausted prefixes included, not a rerun; every positive processed cell has its four neighbours discovered; and
  every discovered cell is the origin or a neighbour of a positive cell.
* The commission's claims, for `exploration R ov fuel`: duplicate-freedom (each cell is looked up at most once),
  queue/processed disjointness, the partition of the processed cells into E and F by the captured answers,
  provenance; every external event is a lawful visitedness question outside the original dom(N) carrying the
  answer used, stored reads emit none (`VisQuestion` has no rotor or parity form at all); the separate counts of
  all lookups and of the external questions among them (`exploration_externalQuestions_le`,
  `exploration_lookups_eq`), one fuel unit per processed cell; and stability under larger fuel once complete.
* On completion, for arbitrary inputs: every neighbour of a cell of E has been processed and its captured answer
  places it in E or F (`exploration_frontier`). This is NOT the completeness of E as a visited set, which needs an
  authentic input and the walk's connectivity (`ExplorationCorrectness.lean`): for an inconsistent oracle the
  explored component need not be all true answers, and the fuel may run out.
* **Footprint determinism** (item 5, first part: `explore_det`, `exploration_det`, `completedOutput_det`), for
  arbitrary `R` and fuel: a second visitedness oracle that agrees with the first execution's recorded external
  questions — nothing is required anywhere else — produces the same state, so the same output and the same
  transcript.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Membership in E, F and the processed cells -/

/-- A cell is in E exactly when it was processed with the answer true. -/
theorem mem_positives (s : ExploreState) (x : Cell) : x ∈ s.positives ↔ (x, true) ∈ s.processed := by
  show x ∈ (s.processed.filter (fun p => p.2)).map Prod.fst ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨y, b⟩, hy, rfl⟩
    rw [List.mem_filter] at hy
    cases b with
    | true => exact hy.1
    | false => exact absurd hy.2 Bool.false_ne_true
  · intro h
    exact ⟨(x, true), List.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

/-- A cell is in F exactly when it was processed with the answer false. -/
theorem mem_negatives (s : ExploreState) (x : Cell) : x ∈ s.negatives ↔ (x, false) ∈ s.processed := by
  show x ∈ (s.processed.filter (fun p => !p.2)).map Prod.fst ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨y, b⟩, hy, rfl⟩
    rw [List.mem_filter] at hy
    cases b with
    | true => exact absurd hy.2 Bool.false_ne_true
    | false => exact hy.1
  · intro h
    exact ⟨(x, false), List.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

/-- A processed cell carries some captured answer. -/
theorem mem_processed_fst (s : ExploreState) (x : Cell) :
    x ∈ s.processed.map Prod.fst ↔ ∃ b : Bool, (x, b) ∈ s.processed := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨y, b⟩, hy, rfl⟩
    exact ⟨b, hy⟩
  · rintro ⟨b, hb⟩
    exact ⟨(x, b), hb, rfl⟩

/-- The processed cells are E together with F. -/
theorem mem_processed_iff (s : ExploreState) (x : Cell) :
    x ∈ s.processed.map Prod.fst ↔ x ∈ s.positives ∨ x ∈ s.negatives := by
  rw [mem_processed_fst, mem_positives, mem_negatives]
  constructor
  · rintro ⟨b, hb⟩
    cases b with
    | true => exact Or.inl hb
    | false => exact Or.inr hb
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

/-- Splitting by a Boolean field counts every entry once. -/
theorem length_filter_snd_add (l : List (Cell × Bool)) :
    (l.filter (fun p => p.2)).length + (l.filter (fun p => !p.2)).length = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, b⟩ := p
    cases b with
    | true =>
      show ((x, true) :: l.filter (fun p => p.2)).length + (l.filter (fun p => !p.2)).length = l.length + 1
      rw [List.length_cons]
      omega
    | false =>
      show (l.filter (fun p => p.2)).length + ((x, false) :: l.filter (fun p => !p.2)).length = l.length + 1
      rw [List.length_cons]
      omega

/-- All lookups are those answered true and those answered false. -/
theorem ExploreState.lookups_eq (s : ExploreState) : s.lookups = s.positives.length + s.negatives.length := by
  show s.processed.length =
    ((s.processed.filter (fun p => p.2)).map Prod.fst).length +
      ((s.processed.filter (fun p => !p.2)).map Prod.fst).length
  rw [List.length_map, List.length_map, length_filter_snd_add]

/-- With duplicate-free first components, a cell carries one captured answer. -/
theorem snd_eq_of_nodup_fst (l : List (Cell × Bool)) (hl : (l.map Prod.fst).Nodup) (x : Cell) (b b' : Bool)
    (hb : (x, b) ∈ l) (hb' : (x, b') ∈ l) : b = b' := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons p l ih =>
    have hl' := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hb with h1 | h1
    · rcases List.mem_cons.mp hb' with h2 | h2
      · rw [← h1] at h2
        exact (Prod.mk.inj h2).2.symm
      · rw [← h1] at hl'
        exact absurd (List.mem_map.mpr ⟨(x, b'), h2, rfl⟩) hl'.1
    · rcases List.mem_cons.mp hb' with h2 | h2
      · rw [← h2] at hl'
        exact absurd (List.mem_map.mpr ⟨(x, b), h1, rfl⟩) hl'.1
      · exact ih hl'.2 h1 h2

/-- Appending a new cell keeps a list duplicate-free. -/
theorem nodup_append_singleton {l : List Cell} {y : Cell} (hl : l.Nodup) (hy : y ∉ l) : (l ++ [y]).Nodup :=
  List.nodup_append.mpr ⟨hl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
    fun a ha b hb hab => hy (by rw [List.mem_singleton.mp hb] at hab; rw [← hab]; exact ha)⟩

/-! ## Enqueueing -/

/-- Enqueueing processes nothing. -/
theorem enqueueNew_processed (s : ExploreState) (ys : List Cell) : (enqueueNew s ys).processed = s.processed := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y ∈ s.discovered
    · rw [enqueueNew_cons_mem s y ys h]
      exact ih s
    · rw [enqueueNew_cons_new s y ys h]
      exact ih (s.enqueue y)

/-- Enqueueing asks nothing. -/
theorem enqueueNew_transcript (s : ExploreState) (ys : List Cell) :
    (enqueueNew s ys).transcript = s.transcript := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y ∈ s.discovered
    · rw [enqueueNew_cons_mem s y ys h]
      exact ih s
    · rw [enqueueNew_cons_new s y ys h]
      exact ih (s.enqueue y)

/-- Enqueueing appends the SAME new cells, drawn from the list, to the queue and to the discovered cells. -/
theorem enqueueNew_append (s : ExploreState) (ys : List Cell) :
    ∃ new : List Cell, (enqueueNew s ys).queue = s.queue ++ new ∧
      (enqueueNew s ys).discovered = s.discovered ++ new ∧ ∀ y ∈ new, y ∈ ys := by
  induction ys generalizing s with
  | nil => exact ⟨[], (List.append_nil _).symm, (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩
  | cons y ys ih =>
    by_cases h : y ∈ s.discovered
    · obtain ⟨new, hq, hd, hm⟩ := ih s
      rw [enqueueNew_cons_mem s y ys h]
      exact ⟨new, hq, hd, fun z hz => List.mem_cons_of_mem y (hm z hz)⟩
    · obtain ⟨new, hq, hd, hm⟩ := ih (s.enqueue y)
      rw [enqueueNew_cons_new s y ys h]
      refine ⟨y :: new, ?_, ?_, ?_⟩
      · rw [hq]
        exact List.append_assoc s.queue [y] new
      · rw [hd]
        exact List.append_assoc s.discovered [y] new
      · intro z hz
        rcases List.mem_cons.mp hz with hzy | hz
        · rw [hzy]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (hm z hz)

/-- Enqueueing keeps the discovered cells duplicate-free. -/
theorem enqueueNew_nodup (s : ExploreState) (ys : List Cell) (hs : s.discovered.Nodup) :
    (enqueueNew s ys).discovered.Nodup := by
  induction ys generalizing s with
  | nil => exact hs
  | cons y ys ih =>
    by_cases h : y ∈ s.discovered
    · rw [enqueueNew_cons_mem s y ys h]
      exact ih s hs
    · rw [enqueueNew_cons_new s y ys h]
      exact ih (s.enqueue y) (nodup_append_singleton hs h)

/-- Enqueueing forgets no discovered cell. -/
theorem mem_enqueueNew_of_mem (s : ExploreState) (ys : List Cell) (z : Cell) (hz : z ∈ s.discovered) :
    z ∈ (enqueueNew s ys).discovered := by
  obtain ⟨new, _, hd, _⟩ := enqueueNew_append s ys
  rw [hd]
  exact List.mem_append_left new hz

/-- After enqueueing, every cell of the list is discovered. -/
theorem enqueueNew_covers (s : ExploreState) (ys : List Cell) : ∀ z ∈ ys, z ∈ (enqueueNew s ys).discovered := by
  induction ys generalizing s with
  | nil => exact fun z hz => absurd hz List.not_mem_nil
  | cons y ys ih =>
    intro z hz
    by_cases h : y ∈ s.discovered
    · rw [enqueueNew_cons_mem s y ys h]
      rcases List.mem_cons.mp hz with hzy | hz
      · rw [hzy]
        exact mem_enqueueNew_of_mem s ys y h
      · exact ih s z hz
    · rw [enqueueNew_cons_new s y ys h]
      rcases List.mem_cons.mp hz with hzy | hz
      · rw [hzy]
        exact mem_enqueueNew_of_mem (s.enqueue y) ys y (List.mem_append_right s.discovered List.mem_cons_self)
      · exact ih (s.enqueue y) z hz

/-! ## One step -/

/-- A step appends exactly the processed head with its captured answer. -/
theorem stepWith_processed (s : ExploreState) (u : Cell) (rest : List Cell) (a : Bool × List VisQuestion) :
    (s.stepWith u rest a).processed = s.processed ++ [(u, a.1)] := by
  by_cases ha : a.1 = true
  · rw [stepWith_true s u rest a ha, enqueueNew_processed]
    rfl
  · rw [stepWith_false s u rest a (Bool.eq_false_of_ne_true ha)]
    rfl

/-- A step appends exactly the questions of its lookup to the transcript. -/
theorem stepWith_transcript (s : ExploreState) (u : Cell) (rest : List Cell) (a : Bool × List VisQuestion) :
    (s.stepWith u rest a).transcript = s.transcript ++ a.2 := by
  by_cases ha : a.1 = true
  · rw [stepWith_true s u rest a ha, enqueueNew_transcript]
    rfl
  · rw [stepWith_false s u rest a (Bool.eq_false_of_ne_true ha)]
    rfl

/-- A step removes the head from the queue and appends the same new cells — neighbours of the head, and only after
a true answer — to the queue and to the discovered cells. -/
theorem stepWith_append (s : ExploreState) (u : Cell) (rest : List Cell) (a : Bool × List VisQuestion) :
    ∃ new : List Cell, (s.stepWith u rest a).queue = rest ++ new ∧
      (s.stepWith u rest a).discovered = s.discovered ++ new ∧ ∀ y ∈ new, y ∈ neighbours4 u ∧ a.1 = true := by
  by_cases ha : a.1 = true
  · rw [stepWith_true s u rest a ha]
    obtain ⟨new, hq, hd, hm⟩ := enqueueNew_append (s.afterLookup u rest a) (neighbours4 u)
    exact ⟨new, hq, hd, fun y hy => ⟨hm y hy, ha⟩⟩
  · rw [stepWith_false s u rest a (Bool.eq_false_of_ne_true ha)]
    exact ⟨[], (List.append_nil _).symm, (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩

/-- After a true answer all four neighbours of the head are discovered. -/
theorem stepWith_covers (s : ExploreState) (u : Cell) (rest : List Cell) (a : Bool × List VisQuestion)
    (ha : a.1 = true) : ∀ y ∈ neighbours4 u, y ∈ (s.stepWith u rest a).discovered := by
  rw [stepWith_true s u rest a ha]
  exact enqueueNew_covers (s.afterLookup u rest a) (neighbours4 u)

/-- A step keeps the discovered cells duplicate-free. -/
theorem stepWith_nodup (s : ExploreState) (u : Cell) (rest : List Cell) (a : Bool × List VisQuestion)
    (hs : s.discovered.Nodup) : (s.stepWith u rest a).discovered.Nodup := by
  by_cases ha : a.1 = true
  · rw [stepWith_true s u rest a ha]
    exact enqueueNew_nodup (s.afterLookup u rest a) (neighbours4 u) hs
  · rw [stepWith_false s u rest a (Bool.eq_false_of_ne_true ha)]
    exact hs

/-- The processed cells after a step at the head `u`. -/
theorem exploreStep_processed (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (s : ExploreState) (u : Cell) (rest : List Cell) (h : s.queue = u :: rest) :
    (exploreStep R ov s).processed = s.processed ++ [(u, (visitedLookupQ R ov u).1)] := by
  rw [exploreStep_cons R ov s u rest h]
  exact stepWith_processed s u rest (visitedLookupQ R ov u)

/-- The transcript after a step at the head `u`: the questions of that one lookup are appended. -/
theorem exploreStep_transcript (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (s : ExploreState) (u : Cell) (rest : List Cell) (h : s.queue = u :: rest) :
    (exploreStep R ov s).transcript = s.transcript ++ (visitedLookupQ R ov u).2 := by
  rw [exploreStep_cons R ov s u rest h]
  exact stepWith_transcript s u rest (visitedLookupQ R ov u)

/-- The queue and the discovered cells after a step at the head `u`. -/
theorem exploreStep_append (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (s : ExploreState) (u : Cell) (rest : List Cell) (h : s.queue = u :: rest) :
    ∃ new : List Cell, (exploreStep R ov s).queue = rest ++ new ∧
      (exploreStep R ov s).discovered = s.discovered ++ new ∧
      ∀ y ∈ new, y ∈ neighbours4 u ∧ (visitedLookupQ R ov u).1 = true := by
  rw [exploreStep_cons R ov s u rest h]
  exact stepWith_append s u rest (visitedLookupQ R ov u)

/-- A step at a nonempty queue processes exactly one cell. -/
theorem exploreStep_processed_length (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (s : ExploreState) (h : s.queue ≠ []) : (exploreStep R ov s).processed.length = s.processed.length + 1 := by
  obtain ⟨u, rest, hq⟩ := List.exists_cons_of_ne_nil h
  rw [exploreStep_processed R ov s u rest hq, List.length_append, List.length_singleton]

/-- A step extends the processed cells. -/
theorem exploreStep_processed_prefix (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (s : ExploreState) : s.processed <+: (exploreStep R ov s).processed := by
  cases hq : s.queue with
  | nil => exact ⟨[], by rw [exploreStep_empty R ov s hq, List.append_nil]⟩
  | cons u rest => exact ⟨_, (exploreStep_processed R ov s u rest hq).symm⟩

/-- A step extends the transcript. -/
theorem exploreStep_transcript_prefix (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (s : ExploreState) : s.transcript <+: (exploreStep R ov s).transcript := by
  cases hq : s.queue with
  | nil => exact ⟨[], by rw [exploreStep_empty R ov s hq, List.append_nil]⟩
  | cons u rest => exact ⟨_, (exploreStep_transcript R ov s u rest hq).symm⟩

/-- A step extends the discovered cells. -/
theorem exploreStep_discovered_prefix (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (s : ExploreState) : s.discovered <+: (exploreStep R ov s).discovered := by
  cases hq : s.queue with
  | nil => exact ⟨[], by rw [exploreStep_empty R ov s hq, List.append_nil]⟩
  | cons u rest =>
    obtain ⟨new, _, hd, _⟩ := exploreStep_append R ov s u rest hq
    exact ⟨new, hd.symm⟩

/-! ## Runs: prefixes and fuel accounting -/

/-- A run extends the processed cells: they are never rewritten. -/
theorem explore_processed_prefix (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat)
    (s : ExploreState) : s.processed <+: (explore R ov n s).processed := by
  induction n generalizing s with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    cases hq : s.queue with
    | nil => exact ⟨[], by rw [explore_succ_empty R ov n s hq, List.append_nil]⟩
    | cons u rest =>
      rw [explore_succ_cons R ov n s u rest hq]
      exact (exploreStep_processed_prefix R ov s).trans (ih (exploreStep R ov s))

/-- A run extends the transcript: it is the chronological record of the run actually produced. -/
theorem explore_transcript_prefix (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat)
    (s : ExploreState) : s.transcript <+: (explore R ov n s).transcript := by
  induction n generalizing s with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    cases hq : s.queue with
    | nil => exact ⟨[], by rw [explore_succ_empty R ov n s hq, List.append_nil]⟩
    | cons u rest =>
      rw [explore_succ_cons R ov n s u rest hq]
      exact (exploreStep_transcript_prefix R ov s).trans (ih (exploreStep R ov s))

/-- A run extends the discovered cells. -/
theorem explore_discovered_prefix (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat)
    (s : ExploreState) : s.discovered <+: (explore R ov n s).discovered := by
  induction n generalizing s with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    cases hq : s.queue with
    | nil => exact ⟨[], by rw [explore_succ_empty R ov n s hq, List.append_nil]⟩
    | cons u rest =>
      rw [explore_succ_cons R ov n s u rest hq]
      exact (exploreStep_discovered_prefix R ov s).trans (ih (exploreStep R ov s))

/-- At most one processed cell per fuel unit. -/
theorem explore_processed_length_le (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat)
    (s : ExploreState) : (explore R ov n s).processed.length ≤ s.processed.length + n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases hq : s.queue with
    | nil =>
      rw [explore_succ_empty R ov n s hq]
      exact Nat.le_add_right _ _
    | cons u rest =>
      rw [explore_succ_cons R ov n s u rest hq]
      have h1 := ih (exploreStep R ov s)
      have h2 := exploreStep_processed_length R ov s (by rw [hq]; exact List.cons_ne_nil u rest)
      omega

/-- With work still pending no step was skipped: every fuel unit processed one cell. -/
theorem explore_processed_length_of_pending (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (n : Nat) (s : ExploreState) (h : (explore R ov n s).queue ≠ []) :
    (explore R ov n s).processed.length = s.processed.length + n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases hq : s.queue with
    | nil =>
      rw [explore_succ_empty R ov n s hq] at h
      exact absurd hq h
    | cons u rest =>
      rw [explore_succ_cons R ov n s u rest hq] at h ⊢
      have h1 := ih (exploreStep R ov s) h
      have h2 := exploreStep_processed_length R ov s (by rw [hq]; exact List.cons_ne_nil u rest)
      omega

/-! ## The execution invariant -/

/-- **The execution invariant**, for arbitrary `R` and `ov`. `fifo`: the discovered cells are the processed cells
followed by the queue (so the queue and the processed cells are disjoint and together are the discovered cells);
`nodup`: no cell is discovered twice; `answers`: every captured answer is the T_i lookup; `transcript`: the
transcript is the list of the processed cells outside dom(N) with their captured answers, in processing order;
`expanded`: a positive processed cell has its four neighbours discovered; `provenance`: a discovered cell is the
origin or a neighbour of a cell of E. -/
structure ExploreInv (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (s : ExploreState) :
    Prop where
  fifo : s.discovered = s.processed.map Prod.fst ++ s.queue
  nodup : s.discovered.Nodup
  answers : ∀ p ∈ s.processed, p.2 = visitedLookup R.erase ov p.1
  transcript : s.transcript =
    (s.processed.filter (fun p => decide (¬ R.erase.NDom p.1))).map (fun p => (⟨p.1, p.2⟩ : VisQuestion))
  expanded : ∀ p ∈ s.processed, p.2 = true → ∀ y ∈ neighbours4 p.1, y ∈ s.discovered
  provenance : ∀ y ∈ s.discovered, y = (0, 0) ∨ ∃ x ∈ s.positives, ∃ d : Side, y = neighbour x d

/-- The questions of one lookup, as the transcript invariant reads them: one question exactly when the cell lies
outside dom(N), with the value used. -/
theorem visitedLookupQ_snd_filter (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : Cell) :
    (visitedLookupQ R ov u).2 =
      ([(u, (visitedLookupQ R ov u).1)].filter (fun p => decide (¬ R.erase.NDom p.1))).map
        (fun p => (⟨p.1, p.2⟩ : VisQuestion)) := by
  by_cases h : R.erase.NDom u
  · have hfil : ([(u, (visitedLookupQ R ov u).1)].filter (fun p : Cell × Bool => decide (¬ R.erase.NDom p.1))) =
        [] :=
      List.filter_cons_of_neg (fun hd => of_decide_eq_true hd h)
    rw [hfil, visitedLookupQ_stored R ov u h]
    rfl
  · have hfil : ([(u, (visitedLookupQ R ov u).1)].filter (fun p : Cell × Bool => decide (¬ R.erase.NDom p.1))) =
        [(u, (visitedLookupQ R ov u).1)] :=
      List.filter_cons_of_pos (decide_eq_true h)
    rw [hfil, visitedLookupQ_oracle R ov u h]
    rfl

/-- The start satisfies the invariant. -/
theorem exploreInv_init (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    ExploreInv R ov ExploreState.init :=
  ⟨rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ h => absurd h List.not_mem_nil, rfl,
    fun _ h => absurd h List.not_mem_nil, fun _ hy => Or.inl (List.mem_singleton.mp hy)⟩

/-- Every step preserves the invariant. -/
theorem exploreInv_step (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (s : ExploreState)
    (hI : ExploreInv R ov s) : ExploreInv R ov (exploreStep R ov s) := by
  cases hq : s.queue with
  | nil =>
    rw [exploreStep_empty R ov s hq]
    exact hI
  | cons u rest =>
    obtain ⟨new, hqn, hdn, hnew⟩ := exploreStep_append R ov s u rest hq
    have hP := exploreStep_processed R ov s u rest hq
    have hT := exploreStep_transcript R ov s u rest hq
    have hpos : ∀ x, x ∈ s.positives → x ∈ (exploreStep R ov s).positives := by
      intro x hx
      rw [mem_positives] at hx ⊢
      rw [hP]
      exact List.mem_append_left _ hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdn, hP, hqn, List.map_append, hI.fifo, hq, List.append_assoc, List.append_assoc]
      rfl
    · rw [exploreStep_cons R ov s u rest hq]
      exact stepWith_nodup s u rest _ hI.nodup
    · intro p hp
      rw [hP] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hI.answers p hp
      · rw [List.mem_singleton.mp hp]
        exact visitedLookupQ_fst R ov u
    · rw [hT, hP, List.filter_append, List.map_append, ← hI.transcript, ← visitedLookupQ_snd_filter R ov u]
    · intro p hp hp2 y hy
      rw [hP] at hp
      rcases List.mem_append.mp hp with hp | hp
      · rw [hdn]
        exact List.mem_append_left new (hI.expanded p hp hp2 y hy)
      · have hpu : p = (u, (visitedLookupQ R ov u).1) := List.mem_singleton.mp hp
        rw [hpu] at hp2 hy
        rw [exploreStep_cons R ov s u rest hq]
        exact stepWith_covers s u rest _ hp2 y hy
    · intro y hy
      rw [hdn] at hy
      rcases List.mem_append.mp hy with hy | hy
      · rcases hI.provenance y hy with h0 | ⟨x, hx, d, hxd⟩
        · exact Or.inl h0
        · exact Or.inr ⟨x, hpos x hx, d, hxd⟩
      · obtain ⟨hyn, htrue⟩ := hnew y hy
        obtain ⟨d, hd⟩ := (mem_neighbours4 u y).mp hyn
        refine Or.inr ⟨u, ?_, d, hd⟩
        rw [mem_positives, hP, htrue]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- Every run preserves the invariant. -/
theorem exploreInv_explore (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat)
    (s : ExploreState) (hI : ExploreInv R ov s) : ExploreInv R ov (explore R ov n s) := by
  induction n generalizing s with
  | zero => exact hI
  | succ n ih =>
    cases hq : s.queue with
    | nil =>
      rw [explore_succ_empty R ov n s hq]
      exact hI
    | cons u rest =>
      rw [explore_succ_cons R ov n s u rest hq]
      exact ih (exploreStep R ov s) (exploreInv_step R ov s hI)

/-- **The invariant of every exploration**, for arbitrary `R`, `ov` and fuel. -/
theorem exploration_inv (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    ExploreInv R ov (exploration R ov fuel) :=
  exploreInv_explore R ov fuel ExploreState.init (exploreInv_init R ov)

/-! ## The commission's item 3, for `exploration R ov fuel` (arbitrary inputs) -/

/-- The FIFO structure: the discovered cells are the processed cells followed by the queue. -/
theorem exploration_discovered_eq (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (exploration R ov fuel).discovered =
      (exploration R ov fuel).processed.map Prod.fst ++ (exploration R ov fuel).queue :=
  (exploration_inv R ov fuel).fifo

/-- **Each cell is looked up at most once.** -/
theorem exploration_processed_nodup (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) : ((exploration R ov fuel).processed.map Prod.fst).Nodup := by
  have h := (exploration_inv R ov fuel).nodup
  rw [exploration_discovered_eq] at h
  exact (List.nodup_append.mp h).1

/-- The queue has no duplicate. -/
theorem exploration_queue_nodup (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (exploration R ov fuel).queue.Nodup := by
  have h := (exploration_inv R ov fuel).nodup
  rw [exploration_discovered_eq] at h
  exact (List.nodup_append.mp h).2.1

/-- The discovered cells have no duplicate. -/
theorem exploration_discovered_nodup (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) : (exploration R ov fuel).discovered.Nodup :=
  (exploration_inv R ov fuel).nodup

/-- E has no duplicate. -/
theorem exploration_positives_nodup (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) : (exploration R ov fuel).positives.Nodup :=
  (exploration_processed_nodup R ov fuel).sublist (List.filter_sublist.map Prod.fst)

/-- F has no duplicate. -/
theorem exploration_negatives_nodup (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) : (exploration R ov fuel).negatives.Nodup :=
  (exploration_processed_nodup R ov fuel).sublist (List.filter_sublist.map Prod.fst)

/-- The queue and the processed cells are disjoint. -/
theorem exploration_queue_disjoint (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (x : Cell) (hx : x ∈ (exploration R ov fuel).queue) : x ∉ (exploration R ov fuel).processed.map Prod.fst := by
  have h := (exploration_inv R ov fuel).nodup
  rw [exploration_discovered_eq] at h
  exact fun hp => (List.nodup_append.mp h).2.2 x hp x hx rfl

/-- The partition: a processed cell lies in E or in F ... -/
theorem exploration_mem_processed_iff (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (x : Cell) :
    x ∈ (exploration R ov fuel).processed.map Prod.fst ↔
      x ∈ (exploration R ov fuel).positives ∨ x ∈ (exploration R ov fuel).negatives :=
  mem_processed_iff _ x

/-- ... and not in both: each processed cell carries one captured answer. -/
theorem exploration_not_mem_both (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (x : Cell) (hp : x ∈ (exploration R ov fuel).positives) : x ∉ (exploration R ov fuel).negatives := by
  intro hn
  have h := snd_eq_of_nodup_fst _ (exploration_processed_nodup R ov fuel) x true false
    ((mem_positives _ x).mp hp) ((mem_negatives _ x).mp hn)
  exact Bool.false_ne_true h.symm

/-- Every captured answer is the T_i lookup. -/
theorem exploration_answers (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (u : Cell) (b : Bool) (h : (u, b) ∈ (exploration R ov fuel).processed) : b = visitedLookup R.erase ov u :=
  (exploration_inv R ov fuel).answers (u, b) h

/-- Provenance: a discovered cell is the origin or a neighbour of a cell of E. -/
theorem exploration_provenance (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (y : Cell) (hy : y ∈ (exploration R ov fuel).discovered) :
    y = (0, 0) ∨ ∃ x ∈ (exploration R ov fuel).positives, ∃ d : Side, y = neighbour x d :=
  (exploration_inv R ov fuel).provenance y hy

/-- The origin is always discovered. -/
theorem exploration_origin_discovered (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) : (0, 0) ∈ (exploration R ov fuel).discovered :=
  (explore_discovered_prefix R ov fuel ExploreState.init).mem (List.mem_singleton.mpr rfl)

/-- **The transcript equation**: the transcript of the state actually produced is the list of its processed cells
outside dom(N) with their captured answers, in processing order. -/
theorem exploration_transcript_eq (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) :
    (exploration R ov fuel).transcript =
      ((exploration R ov fuel).processed.filter (fun p => decide (¬ R.erase.NDom p.1))).map
        (fun p => (⟨p.1, p.2⟩ : VisQuestion)) :=
  (exploration_inv R ov fuel).transcript

/-- **Every external event** is a lawful visitedness question, outside the original dom(N), carrying the answer
actually used, which is the captured answer of a processed cell. -/
theorem exploration_transcript_lawful (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) : ∀ q ∈ (exploration R ov fuel).transcript,
      q.Lawful R ∧ q.answer = visitedLookup R.erase ov q.cell ∧
        (q.cell, q.answer) ∈ (exploration R ov fuel).processed := by
  intro q hq
  have hI := exploration_inv R ov fuel
  rw [hI.transcript, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  rw [List.mem_filter] at hp
  have hl : ¬ R.erase.NDom p.1 := of_decide_eq_true hp.2
  exact ⟨hl, hI.answers p hp.1, hp.1⟩

/-- **Stored reads emit no external question**: no question is ever asked at a cell of dom(N). -/
theorem exploration_stored_silent (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (u : Cell) (hd : R.erase.NDom u) : ∀ q ∈ (exploration R ov fuel).transcript, q.cell ≠ u := by
  intro q hq hqu
  exact (exploration_transcript_lawful R ov fuel q hq).1 (by rw [hqu]; exact hd)

/-- Every lookup made outside dom(N) is recorded, with its captured answer. -/
theorem exploration_outside_recorded (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (u : Cell) (b : Bool) (hu : (u, b) ∈ (exploration R ov fuel).processed)
    (hd : ¬ R.erase.NDom u) : (⟨u, b⟩ : VisQuestion) ∈ (exploration R ov fuel).transcript := by
  rw [exploration_transcript_eq, List.mem_map]
  exact ⟨(u, b), List.mem_filter.mpr ⟨hu, decide_eq_true hd⟩, rfl⟩

/-- **Accounting (all lookups).** The number of pointwise lookups is the number of cells answered true plus the
number answered false. -/
theorem exploration_lookups_eq (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (exploration R ov fuel).lookups =
      (exploration R ov fuel).positives.length + (exploration R ov fuel).negatives.length :=
  ExploreState.lookups_eq _

/-- **Accounting (external questions).** They are exactly the lookups made outside dom(N) ... -/
theorem exploration_externalQuestions_eq (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) :
    (exploration R ov fuel).externalQuestions =
      ((exploration R ov fuel).processed.filter (fun p => decide (¬ R.erase.NDom p.1))).length := by
  show (exploration R ov fuel).transcript.length = _
  rw [exploration_transcript_eq, List.length_map]

/-- ... so there are at most as many external questions as lookups. -/
theorem exploration_externalQuestions_le (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) : (exploration R ov fuel).externalQuestions ≤ (exploration R ov fuel).lookups := by
  rw [exploration_externalQuestions_eq]
  exact List.length_filter_le _ _

/-- No cell is asked twice. -/
theorem exploration_transcript_cells_nodup (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) : ((exploration R ov fuel).transcript.map VisQuestion.cell).Nodup := by
  rw [exploration_transcript_eq, List.map_map]
  exact (exploration_processed_nodup R ov fuel).sublist (List.filter_sublist.map Prod.fst)

/-- **One fuel unit per processed cell**: at most `fuel` lookups. -/
theorem exploration_lookups_le_fuel (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) : (exploration R ov fuel).lookups ≤ fuel :=
  Nat.le_trans (explore_processed_length_le R ov fuel ExploreState.init) (Nat.le_of_eq (Nat.zero_add fuel))

/-- With work pending after the run, every fuel unit was spent on a lookup. -/
theorem exploration_lookups_eq_fuel_of_pending (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (h : (exploration R ov fuel).queue ≠ []) : (exploration R ov fuel).lookups = fuel :=
  (explore_processed_length_of_pending R ov fuel ExploreState.init h).trans (Nat.zero_add fuel)

/-- A longer run extends the processed cells of a shorter one: an exhausted prefix is literally the beginning of the
record of every longer run. -/
theorem exploration_processed_prefix_of_le (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (n m : Nat) (hnm : n ≤ m) : (exploration R ov n).processed <+: (exploration R ov m).processed := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  show (explore R ov n ExploreState.init).processed <+: (explore R ov (n + k) ExploreState.init).processed
  rw [explore_add R ov n k ExploreState.init]
  exact explore_processed_prefix R ov k _

/-- A longer run extends the transcript of a shorter one: the transcript of an exhausted prefix is the beginning of
the transcript of every longer run, not a reconstruction. -/
theorem exploration_transcript_prefix_of_le (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (n m : Nat) (hnm : n ≤ m) : (exploration R ov n).transcript <+: (exploration R ov m).transcript := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  show (explore R ov n ExploreState.init).transcript <+: (explore R ov (n + k) ExploreState.init).transcript
  rw [explore_add R ov n k ExploreState.init]
  exact explore_transcript_prefix R ov k _

/-- **Stability.** Once an execution completes, larger fuel produces the same state: the same cell data, captured
answers and transcript. -/
theorem exploration_stable (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat)
    (h : (exploration R ov n).queue = []) (m : Nat) (hnm : n ≤ m) : exploration R ov m = exploration R ov n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  show explore R ov (n + k) ExploreState.init = explore R ov n ExploreState.init
  rw [explore_add R ov n k ExploreState.init]
  exact explore_of_complete R ov _ h k

/-- Stability of the finished answer. -/
theorem completedOutput_stable (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (n : Nat)
    (h : (exploration R ov n).queue = []) (m : Nat) (hnm : n ≤ m) :
    completedOutput R ov m = completedOutput R ov n := by
  have he := exploration_stable R ov n h m hnm
  rw [completedOutput_of_complete R ov m (by rw [he]; exact h), completedOutput_of_complete R ov n h, he]

/-- On completion the discovered cells are exactly the processed ones. -/
theorem exploration_mem_processed_of_discovered (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (hc : (exploration R ov fuel).queue = []) (y : Cell)
    (hy : y ∈ (exploration R ov fuel).discovered) : ∃ b : Bool, (y, b) ∈ (exploration R ov fuel).processed := by
  rw [exploration_discovered_eq, hc, List.append_nil] at hy
  exact (mem_processed_fst _ y).mp hy

/-- **The frontier on completion (arbitrary inputs).** Every neighbour of a cell of E has been processed, and its
captured answer places it in E or in F. -/
theorem exploration_frontier (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (hc : (exploration R ov fuel).queue = []) :
    ∀ x ∈ (exploration R ov fuel).positives, ∀ d : Side,
      neighbour x d ∈ (exploration R ov fuel).positives ∨ neighbour x d ∈ (exploration R ov fuel).negatives := by
  intro x hx d
  have hd : neighbour x d ∈ (exploration R ov fuel).discovered :=
    (exploration_inv R ov fuel).expanded (x, true) ((mem_positives _ x).mp hx) rfl (neighbour x d)
      ((mem_neighbours4 x _).mpr ⟨d, rfl⟩)
  obtain ⟨b, hb⟩ := exploration_mem_processed_of_discovered R ov fuel hc _ hd
  cases b with
  | true => exact Or.inl ((mem_positives _ _).mpr hb)
  | false => exact Or.inr ((mem_negatives _ _).mpr hb)

/-- On completion E is closed under the neighbours on which the lookup answers true (arbitrary inputs). -/
theorem exploration_positives_closed (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    ∀ x ∈ (exploration R ov fuel).positives, ∀ d : Side,
      visitedLookup R.erase ov (neighbour x d) = true → neighbour x d ∈ (exploration R ov fuel).positives := by
  intro x hx d hv
  rcases exploration_frontier R ov fuel hc x hx d with h | h
  · exact h
  · have hb : false = visitedLookup R.erase ov (neighbour x d) :=
      exploration_answers R ov fuel _ false ((mem_negatives _ _).mp h)
    rw [hv] at hb
    exact absurd hb Bool.false_ne_true


/-! ## Footprint determinism (item 5, first part; arbitrary inputs) -/

/-- **Footprint determinism of runs.** For the same record, fuel and start, a second oracle agreeing with the
recorded external questions of the run gives the same state. Agreement is required ONLY at those questions. -/
theorem explore_det (R : StoredArcState) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    ∀ (n : Nat) (s : ExploreState), (∀ q ∈ (explore R ov n s).transcript, q.AgreesWith R ov') →
      explore R ov' n s = explore R ov n s := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s h
    cases hq : s.queue with
    | nil => rw [explore_succ_empty R ov' n s hq, explore_succ_empty R ov n s hq]
    | cons u rest =>
      rw [explore_succ_cons R ov n s u rest hq] at h
      rw [explore_succ_cons R ov' n s u rest hq, explore_succ_cons R ov n s u rest hq]
      have hagree : ∀ q ∈ (visitedLookupQ R ov u).2, q.AgreesWith R ov' := by
        intro q hq'
        apply h q
        apply (explore_transcript_prefix R ov n (exploreStep R ov s)).mem
        rw [exploreStep_transcript R ov s u rest hq]
        exact List.mem_append_right _ hq'
      have hstep : exploreStep R ov' s = exploreStep R ov s := by
        rw [exploreStep_cons R ov' s u rest hq, exploreStep_cons R ov s u rest hq,
          visitedLookupQ_det R ov ov' u hagree]
      rw [hstep]
      exact ih (exploreStep R ov s) h

/-- **Footprint determinism of the exploration**: the same output and the same transcript. -/
theorem exploration_det (R : StoredArcState) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (exploration R ov fuel).transcript, q.AgreesWith R ov') :
    exploration R ov' fuel = exploration R ov fuel :=
  explore_det R ov ov' fuel ExploreState.init h

/-- Footprint determinism of the finished answer. -/
theorem completedOutput_det (R : StoredArcState) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (h : ∀ q ∈ (exploration R ov fuel).transcript, q.AgreesWith R ov') :
    completedOutput R ov' fuel = completedOutput R ov fuel := by
  have he := exploration_det R ov ov' fuel h
  by_cases hc : (exploration R ov fuel).queue = []
  · rw [completedOutput_of_complete R ov' fuel (by rw [he]; exact hc), completedOutput_of_complete R ov fuel hc, he]
  · rw [completedOutput_of_pending R ov' fuel (by rw [he]; exact hc), completedOutput_of_pending R ov fuel hc]

end TurmiteLean.Parity
