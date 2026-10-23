import TurmiteLean.Parity.ReentryHandoff

/-!
# Logical queries relative to the new record, and their underlying questions over the original record

A computation at the new record R′ with the re-entry adapters (`rotorAdapter R o R′`, `visAdapter R ov R′`)
records LOGICAL queries (`Query`, lawful for R′: a rotor question outside `R′.Material`, a visitedness question
outside `R′.erase.NDom`) carrying its recorded T_{i+2} answers. Each such query is answered by an adapter call,
which in turn asks the ORIGINAL oracles its underlying T_i questions (none when the original record answers,
one otherwise — `ReentryAdapters.lean`). This module translates:

* `requestOfQuery R′ q h`: the logical request of a lawful logical query (the requested cell with its domain
  proof); `Query.answer`: its recorded answer, as an `OracleAnswer`. The logical request with its T_{i+2} answer
  and the underlying T_i questions with their answers are kept distinct throughout.
* `underlyingOf R o ov R′ q h`: the underlying questions of one lawful logical query — exactly the questions
  the adapters make for its request (`evalRequestQ`); stored and forced branches produce none, external
  branches their actual question (`underlyingOf_rotor_old`, `underlyingOf_rotor_external`,
  `underlyingOf_vis_old`, `underlyingOf_vis_external`); lawful for the ORIGINAL record; at most one.
* **Explicit failure**: `underlyingOpt` (and `underlyingListOpt`, `underlyingEventsOpt`) return `none` on an
  unlawful logical query — nothing is discarded and no answer is coerced (`underlyingOpt_unlawful`,
  `underlyingListOpt_unlawful`); on lawful input they return the translation (`underlyingOpt_lawful`,
  `underlyingListOpt_lawful`).
* `underlyingList`: the ordered translation of a lawful logical transcript, preserving order and multiplicity
  — the concatenation of each query's underlying questions (`underlyingList_cons`, `underlyingList_append`);
  it IS the finite evaluator's transcript on the request list of the logical transcript
  (`underlyingList_eq_eval`, through `requestsOfQueries`), lawful for the original record
  (`underlyingList_lawful`), and at most as long as the logical transcript (`underlyingList_length`).
* **Answer provenance**: `AnswersAdapted` says that every recorded logical answer is the adapters' own value;
  it holds whenever the logical transcript agrees with the adapters that produced it
  (`answersAdapted_of_agrees`), and then the evaluator's values on the request list are exactly the recorded
  answers (`evalRequests_values_of_answers`). With provenance, agreement on the UNDERLYING questions transports
  to agreement of the adapted oracles at the logical queries actually made (`agrees_of_underlying`) — the step
  the adapted tracer's determinism rests on; no agreement at unqueried cells is assumed.
* **Timestamps**: the recorded logical answers are T_{i+2} values (`logicalAnswer_timestamps`), the underlying
  answers are T_i values that are also T_{i+2} values (`underlyingList_timestamps`), under the local adapter
  hypotheses only.
* Event lists: `underlyingEvents` replaces each question event by its underlying question events and keeps
  every parity-input event unchanged, in its original position (`underlyingEvents_input`,
  `underlyingEvents_queries_input`, `mem_underlyingEvents_input`).
-/

namespace TurmiteLean.Parity
open Classical

/-- The recorded answer of a logical query, as an oracle answer. -/
def Query.answer : Query → OracleAnswer
  | .rotor _ r => .rotor r
  | .vis _ b => .vis b

/-- The logical request of a lawful logical query relative to the new record: the requested cell with its
domain proof. -/
def requestOfQuery (R' : StoredArcState) : (q : Query) → q.Lawful R' → OracleRequest R'
  | .rotor x _, h => .rotor ⟨x, h⟩
  | .vis u _, h => .vis ⟨u, h⟩

theorem requestOfQuery_rotor (R' : StoredArcState) (x : Cell) (r : Rotor) (h : ¬ R'.Material x) :
    requestOfQuery R' (.rotor x r) h = .rotor ⟨x, h⟩ := rfl

theorem requestOfQuery_vis (R' : StoredArcState) (u : Cell) (b : Bool) (h : ¬ R'.erase.NDom u) :
    requestOfQuery R' (.vis u b) h = .vis ⟨u, h⟩ := rfl

/-- The request list of a lawful logical transcript, in order. -/
def requestsOfQueries (R' : StoredArcState) : (ts : List Query) → (∀ q ∈ ts, q.Lawful R') → List (OracleRequest R')
  | [], _ => []
  | q :: ts, h => requestOfQuery R' q (h q (List.mem_cons_self ..)) :: requestsOfQueries R' ts (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

theorem requestsOfQueries_nil (R' : StoredArcState) (h : ∀ q ∈ ([] : List Query), q.Lawful R') : requestsOfQueries R' [] h = [] := rfl

theorem requestsOfQueries_cons (R' : StoredArcState) (q : Query) (ts : List Query) (h : ∀ q' ∈ q :: ts, q'.Lawful R') :
    requestsOfQueries R' (q :: ts) h =
      requestOfQuery R' q (h q (List.mem_cons_self ..)) :: requestsOfQueries R' ts (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) := rfl

theorem requestsOfQueries_length (R' : StoredArcState) (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') :
    (requestsOfQueries R' ts h).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons q ts ih =>
    rw [requestsOfQueries_cons, List.length_cons, List.length_cons, ih]

theorem requestsOfQueries_congr (R' : StoredArcState) (ts ts' : List Query) (e : ts = ts') (h : ∀ q ∈ ts, q.Lawful R')
    (h' : ∀ q ∈ ts', q.Lawful R') : requestsOfQueries R' ts h = requestsOfQueries R' ts' h' := by
  subst e
  rfl

section Bridge
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-! ## One logical query -/

/-- The underlying questions of one lawful logical query: those the adapters make for its request. -/
noncomputable def underlyingOf (q : Query) (h : q.Lawful R') : List Query :=
  (evalRequestQ R o ov R' (requestOfQuery R' q h)).2

theorem underlyingOf_rotor (x : Cell) (r : Rotor) (h : ¬ R'.Material x) :
    underlyingOf R o ov R' (.rotor x r) h = (rotorAdapterQ R o R' ⟨x, h⟩).2 := rfl

theorem underlyingOf_vis (u : Cell) (b : Bool) (h : ¬ R'.erase.NDom u) :
    underlyingOf R o ov R' (.vis u b) h = (visAdapterQ R ov R' ⟨u, h⟩).2 := rfl

/-- **Stored branch**: a rotor question at a cell of the OLD material has no underlying question. -/
theorem underlyingOf_rotor_old (x : Cell) (r : Rotor) (h : ¬ R'.Material x) (hm : R.Material x) :
    underlyingOf R o ov R' (.rotor x r) h = [] :=
  rotorAdapterQ_snd_old R o R' ⟨x, h⟩ hm

/-- **External branch**: outside the old material the actual rotor question, with the original oracle's answer. -/
theorem underlyingOf_rotor_external (x : Cell) (r : Rotor) (h : ¬ R'.Material x) (hm : ¬ R.Material x) :
    underlyingOf R o ov R' (.rotor x r) h = [.rotor x (o ⟨x, hm⟩)] :=
  rotorAdapterQ_snd_external R o R' ⟨x, h⟩ hm

/-- **Forced or stored branch**: no underlying visitedness question. -/
theorem underlyingOf_vis_old (u : Cell) (b : Bool) (h : ¬ R'.erase.NDom u) (hs : ForcedVisited R u ∨ R.erase.NDom u) :
    underlyingOf R o ov R' (.vis u b) h = [] :=
  visAdapterQ_noQuery R ov R' ⟨u, h⟩ hs

theorem underlyingOf_vis_external (u : Cell) (b : Bool) (h : ¬ R'.erase.NDom u) (hf : ¬ ForcedVisited R u)
    (hn : ¬ R.erase.NDom u) : underlyingOf R o ov R' (.vis u b) h = [.vis u (ov ⟨u, hn⟩)] :=
  visAdapterQ_snd_external R ov R' ⟨u, h⟩ hf hn

/-- Every underlying question is lawful for the ORIGINAL record. -/
theorem underlyingOf_lawful (q : Query) (h : q.Lawful R') : ∀ q' ∈ underlyingOf R o ov R' q h, q'.Lawful R :=
  evalRequestQ_lawful R o ov R' _

theorem underlyingOf_length (q : Query) (h : q.Lawful R') : (underlyingOf R o ov R' q h).length ≤ 1 :=
  evalRequestQ_length R o ov R' _

/-- Explicit failure: the translation of a logical query, `none` when it is unlawful for the new record. -/
noncomputable def underlyingOpt (q : Query) : Option (List Query) :=
  if h : q.Lawful R' then some (underlyingOf R o ov R' q h) else none

theorem underlyingOpt_lawful (q : Query) (h : q.Lawful R') : underlyingOpt R o ov R' q = some (underlyingOf R o ov R' q h) := by
  simp only [underlyingOpt, h, ↓reduceDIte]

/-- **An unlawful logical query is refused**, never discarded or coerced. -/
theorem underlyingOpt_unlawful (q : Query) (h : ¬ q.Lawful R') : underlyingOpt R o ov R' q = none := by
  simp only [underlyingOpt, h, ↓reduceDIte]

/-! ## Lists: order and multiplicity preserved -/

/-- The ordered translation of a lawful logical transcript: each query's underlying questions, in order. -/
noncomputable def underlyingList : (ts : List Query) → (∀ q ∈ ts, q.Lawful R') → List Query
  | [], _ => []
  | q :: ts, h =>
    underlyingOf R o ov R' q (h q (List.mem_cons_self ..)) ++
      underlyingList ts (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

theorem underlyingList_nil (h : ∀ q ∈ ([] : List Query), q.Lawful R') : underlyingList R o ov R' [] h = [] := rfl

theorem underlyingList_cons (q : Query) (ts : List Query) (h : ∀ q' ∈ q :: ts, q'.Lawful R') :
    underlyingList R o ov R' (q :: ts) h =
      underlyingOf R o ov R' q (h q (List.mem_cons_self ..)) ++
        underlyingList R o ov R' ts (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) := rfl

theorem underlyingList_congr (ts ts' : List Query) (e : ts = ts') (h : ∀ q ∈ ts, q.Lawful R') (h' : ∀ q ∈ ts', q.Lawful R') :
    underlyingList R o ov R' ts h = underlyingList R o ov R' ts' h' := by
  subst e
  rfl

theorem underlyingList_append (l₁ l₂ : List Query) (h : ∀ q ∈ l₁ ++ l₂, q.Lawful R') :
    underlyingList R o ov R' (l₁ ++ l₂) h =
      underlyingList R o ov R' l₁ (fun q hq => h q (List.mem_append.mpr (Or.inl hq))) ++
        underlyingList R o ov R' l₂ (fun q hq => h q (List.mem_append.mpr (Or.inr hq))) := by
  induction l₁ with
  | nil => rfl
  | cons q l₁ ih =>
    show underlyingOf R o ov R' q _ ++ underlyingList R o ov R' (l₁ ++ l₂) _ =
      (underlyingOf R o ov R' q _ ++ underlyingList R o ov R' l₁ _) ++ underlyingList R o ov R' l₂ _
    rw [ih, List.append_assoc]

/-- The translation of a transcript known to be an append, with any lawfulness proofs. -/
theorem underlyingList_of_eq_append (ts l₁ l₂ : List Query) (e : ts = l₁ ++ l₂) (h : ∀ q ∈ ts, q.Lawful R')
    (h₁ : ∀ q ∈ l₁, q.Lawful R') (h₂ : ∀ q ∈ l₂, q.Lawful R') :
    underlyingList R o ov R' ts h = underlyingList R o ov R' l₁ h₁ ++ underlyingList R o ov R' l₂ h₂ := by
  subst e
  exact underlyingList_append R o ov R' l₁ l₂ h

theorem underlyingList_of_eq_nil (ts : List Query) (e : ts = []) (h : ∀ q ∈ ts, q.Lawful R') :
    underlyingList R o ov R' ts h = [] := by
  subst e
  rfl

/-- **Ordered substitution = execution accounting of the adapter calls**: the translation of a lawful logical
transcript is the finite evaluator's transcript on its request list. -/
theorem underlyingList_eq_eval (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') :
    underlyingList R o ov R' ts h = (evalRequests R o ov R' (requestsOfQueries R' ts h)).2 := by
  induction ts with
  | nil => rfl
  | cons q ts ih =>
    rw [underlyingList_cons, requestsOfQueries_cons, evalRequests_cons]
    show underlyingOf R o ov R' q _ ++ _ = (evalRequestQ R o ov R' (requestOfQuery R' q _)).2 ++ _
    rw [ih]
    rfl

theorem mem_underlyingList_of_mem (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') (q : Query) (hq : q ∈ ts) (q' : Query)
    (hq' : q' ∈ underlyingOf R o ov R' q (h q hq)) : q' ∈ underlyingList R o ov R' ts h := by
  induction ts with
  | nil => cases hq
  | cons p ts ih =>
    rw [underlyingList_cons, List.mem_append]
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact Or.inl hq'
    · exact Or.inr (ih _ hmem hq')

/-- Lawful access in the ORIGINAL domains. -/
theorem underlyingList_lawful (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') : ∀ q ∈ underlyingList R o ov R' ts h, q.Lawful R := by
  rw [underlyingList_eq_eval]
  exact evalRequests_lawful R o ov R' _

/-- The underlying count is at most the logical count (events, including repeated questions). -/
theorem underlyingList_length (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') :
    (underlyingList R o ov R' ts h).length ≤ ts.length := by
  rw [underlyingList_eq_eval]
  have := evalRequests_length R o ov R' (requestsOfQueries R' ts h)
  rw [requestsOfQueries_length] at this
  exact this

/-- Explicit failure on lists: `none` as soon as one logical query is unlawful. -/
noncomputable def underlyingListOpt : List Query → Option (List Query)
  | [] => some []
  | q :: ts =>
    match underlyingOpt R o ov R' q, underlyingListOpt ts with
    | some u, some rest => some (u ++ rest)
    | _, _ => none

theorem underlyingListOpt_lawful (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') :
    underlyingListOpt R o ov R' ts = some (underlyingList R o ov R' ts h) := by
  induction ts with
  | nil => rfl
  | cons q ts ih =>
    have hq : q.Lawful R' := h q (List.mem_cons_self ..)
    have hrest := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    show (match underlyingOpt R o ov R' q, underlyingListOpt R o ov R' ts with
      | some u, some rest => some (u ++ rest)
      | _, _ => none) = _
    rw [underlyingOpt_lawful R o ov R' q hq, hrest]
    rfl

theorem underlyingListOpt_unlawful (ts : List Query) (h : ∃ q ∈ ts, ¬ q.Lawful R') : underlyingListOpt R o ov R' ts = none := by
  induction ts with
  | nil => obtain ⟨q, hq, _⟩ := h; cases hq
  | cons p ts ih =>
    obtain ⟨q, hq, hnl⟩ := h
    show (match underlyingOpt R o ov R' p, underlyingListOpt R o ov R' ts with
      | some u, some rest => some (u ++ rest)
      | _, _ => none) = none
    rcases List.mem_cons.mp hq with rfl | hmem
    · rw [underlyingOpt_unlawful R o ov R' q hnl]
    · rw [ih ⟨q, hmem, hnl⟩]
      cases underlyingOpt R o ov R' p <;> rfl

/-! ## Answer provenance -/

/-- Every recorded logical answer is the adapters' own value at its request. -/
def AnswersAdapted (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') : Prop :=
  ∀ q (hq : q ∈ ts), q.answer = evalRequest R o ov R' (requestOfQuery R' q (h q hq))

/-- A logical transcript that agrees with the adapters that produced it has adapted answers. -/
theorem answersAdapted_of_agrees (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R')
    (hA : ∀ q ∈ ts, q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R')) : AnswersAdapted R o ov R' ts h := by
  intro q hq
  have hagree := hA q hq
  cases q with
  | rotor x r => exact congrArg OracleAnswer.rotor (hagree (h _ hq)).symm
  | vis u b => exact congrArg OracleAnswer.vis (hagree (h _ hq)).symm

/-- With adapted answers, the evaluator's values on the request list are exactly the recorded answers. -/
theorem evalRequests_values_of_answers (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') (hA : AnswersAdapted R o ov R' ts h) :
    (evalRequests R o ov R' (requestsOfQueries R' ts h)).1 = ts.map Query.answer := by
  rw [evalRequests_fst]
  induction ts with
  | nil => rfl
  | cons q ts ih =>
    rw [requestsOfQueries_cons, List.map_cons, List.map_cons, ← hA q (List.mem_cons_self ..),
      ih _ (fun q' hq' => hA q' (List.mem_cons_of_mem _ hq'))]

/-- **Agreement transport.** With adapted answers, oracles agreeing with every UNDERLYING question agree, as
adapted oracles, with every logical query actually made — the recorded answer is the adapter value, and the
adapter value is determined by its own underlying questions. -/
theorem agrees_of_underlying (o' : {c : Cell // ¬ R.Material c} → Rotor) (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') (hA : AnswersAdapted R o ov R' ts h)
    (hu : ∀ q ∈ underlyingList R o ov R' ts h, q.AgreesWith R o' ov') :
    ∀ q ∈ ts, q.AgreesWith R' (rotorAdapter R o' R') (visAdapter R ov' R') := by
  intro q hq
  have hq' : ∀ q' ∈ underlyingOf R o ov R' q (h q hq), q'.AgreesWith R o' ov' :=
    fun q' hq' => hu q' (mem_underlyingList_of_mem R o ov R' ts h q hq q' hq')
  have hans := hA q hq
  cases q with
  | rotor x r =>
    intro hx
    have hdet := rotorAdapterQ_det R o R' o' ⟨x, h _ hq⟩
      (fun q' hq'' => Query.agreesRotor_of_agreesWith R o' ov' q' (hq' q' hq''))
    have h1 : rotorAdapter R o' R' ⟨x, h _ hq⟩ = rotorAdapter R o R' ⟨x, h _ hq⟩ := by
      rw [← rotorAdapterQ_fst, ← rotorAdapterQ_fst, hdet]
    have h2 : rotorAdapter R o R' ⟨x, h _ hq⟩ = r := (OracleAnswer.rotor.inj hans).symm
    exact h1.trans h2
  | vis u b =>
    intro hu'
    have hdet := visAdapterQ_det R ov R' ov' ⟨u, h _ hq⟩
      (fun q' hq'' => Query.agreesVis_of_agreesWith R o' ov' q' (hq' q' hq''))
    have h1 : visAdapter R ov' R' ⟨u, h _ hq⟩ = visAdapter R ov R' ⟨u, h _ hq⟩ := by
      rw [← visAdapterQ_fst, ← visAdapterQ_fst, hdet]
    have h2 : visAdapter R ov R' ⟨u, h _ hq⟩ = b := (OracleAnswer.vis.inj hans).symm
    exact h1.trans h2

/-! ## Event lists: inputs unchanged, in position -/

/-- The underlying events of a lawful logical event list: each question replaced by its underlying questions,
each parity input kept unchanged in its position. -/
noncomputable def underlyingEvents : (evs : List Event) → (∀ ev ∈ evs, ev.Lawful R') → List Event
  | [], _ => []
  | .query q :: evs, h =>
    (underlyingOf R o ov R' q (h _ (List.mem_cons_self ..))).map Event.query ++
      underlyingEvents evs (fun ev hev => h ev (List.mem_cons_of_mem _ hev))
  | .input req v :: evs, h => .input req v :: underlyingEvents evs (fun ev hev => h ev (List.mem_cons_of_mem _ hev))

theorem underlyingEvents_nil (h : ∀ ev ∈ ([] : List Event), ev.Lawful R') : underlyingEvents R o ov R' [] h = [] := rfl

theorem underlyingEvents_query (q : Query) (evs : List Event) (h : ∀ ev ∈ Event.query q :: evs, ev.Lawful R') :
    underlyingEvents R o ov R' (.query q :: evs) h =
      (underlyingOf R o ov R' q (h _ (List.mem_cons_self ..))).map Event.query ++
        underlyingEvents R o ov R' evs (fun ev hev => h ev (List.mem_cons_of_mem _ hev)) := rfl

/-- **A parity-input event is kept unchanged, in its position.** -/
theorem underlyingEvents_input (req : ParityRequest) (v : Parity) (evs : List Event) (h : ∀ ev ∈ Event.input req v :: evs, ev.Lawful R') :
    underlyingEvents R o ov R' (.input req v :: evs) h =
      .input req v :: underlyingEvents R o ov R' evs (fun ev hev => h ev (List.mem_cons_of_mem _ hev)) := rfl

/-- The translation of a question list (as events) is the translated list (as events). -/
theorem underlyingEvents_queries (qs : List Query) (h : ∀ ev ∈ qs.map Event.query, ev.Lawful R')
    (hq : ∀ q ∈ qs, q.Lawful R') :
    underlyingEvents R o ov R' (qs.map Event.query) h = (underlyingList R o ov R' qs hq).map Event.query := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    show underlyingEvents R o ov R' (Event.query q :: List.map Event.query qs) h =
      List.map Event.query (underlyingList R o ov R' (q :: qs) hq)
    rw [underlyingEvents_query, underlyingList_cons, List.map_append, ih]

/-- The shape of a completed step's events — questions, then the input if any — translates to the translated
questions, then the SAME input events. -/
theorem underlyingEvents_queries_input (qs : List Query) (x : Option (ParityRequest × Parity))
    (h : ∀ ev ∈ qs.map Event.query ++ inputEvents x, ev.Lawful R') (hq : ∀ q ∈ qs, q.Lawful R') :
    underlyingEvents R o ov R' (qs.map Event.query ++ inputEvents x) h =
      (underlyingList R o ov R' qs hq).map Event.query ++ inputEvents x := by
  induction qs with
  | nil =>
    cases x with
    | none => rfl
    | some p =>
      obtain ⟨req, v⟩ := p
      rfl
  | cons q qs ih =>
    show underlyingEvents R o ov R' (Event.query q :: (List.map Event.query qs ++ inputEvents x)) h =
      List.map Event.query (underlyingList R o ov R' (q :: qs) hq) ++ inputEvents x
    rw [underlyingEvents_query, underlyingList_cons, List.map_append, List.append_assoc, ih]

theorem underlyingEvents_lawful (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') :
    ∀ ev ∈ underlyingEvents R o ov R' evs h, ev.Lawful R := by
  induction evs with
  | nil => intro ev hev; cases hev
  | cons e evs ih =>
    intro ev hev
    cases e with
    | query q =>
      rw [underlyingEvents_query, List.mem_append, List.mem_map] at hev
      rcases hev with ⟨q', hq', rfl⟩ | hrest
      · exact underlyingOf_lawful R o ov R' q _ q' hq'
      · exact ih _ ev hrest
    | input req v =>
      rw [underlyingEvents_input] at hev
      rcases List.mem_cons.mp hev with rfl | hrest
      · trivial
      · exact ih _ ev hrest

/-- **Inputs are preserved exactly**: an input event occurs in the translation iff it occurs in the original. -/
theorem mem_underlyingEvents_input (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') (req : ParityRequest) (v : Parity) :
    Event.input req v ∈ underlyingEvents R o ov R' evs h ↔ Event.input req v ∈ evs := by
  induction evs with
  | nil => exact Iff.rfl
  | cons e evs ih =>
    cases e with
    | query q =>
      rw [underlyingEvents_query, List.mem_append, List.mem_map, List.mem_cons]
      constructor
      · rintro (⟨q', _, hq⟩ | hrest)
        · cases hq
        · exact Or.inr ((ih _).mp hrest)
      · rintro (hq | hrest)
        · cases hq
        · exact Or.inr ((ih _).mpr hrest)
    | input req' v' =>
      rw [underlyingEvents_input, List.mem_cons, List.mem_cons, ih]

/-- Explicit failure on event lists. -/
noncomputable def underlyingEventsOpt : List Event → Option (List Event)
  | [] => some []
  | .query q :: evs =>
    match underlyingOpt R o ov R' q, underlyingEventsOpt evs with
    | some u, some rest => some (u.map Event.query ++ rest)
    | _, _ => none
  | .input req v :: evs =>
    match underlyingEventsOpt evs with
    | some rest => some (.input req v :: rest)
    | none => none

theorem underlyingEventsOpt_lawful (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') :
    underlyingEventsOpt R o ov R' evs = some (underlyingEvents R o ov R' evs h) := by
  induction evs with
  | nil => rfl
  | cons e evs ih =>
    have hrest := ih (fun ev hev => h ev (List.mem_cons_of_mem _ hev))
    cases e with
    | query q =>
      have hq : q.Lawful R' := h _ (List.mem_cons_self ..)
      show (match underlyingOpt R o ov R' q, underlyingEventsOpt R o ov R' evs with
        | some u, some rest => some (u.map Event.query ++ rest)
        | _, _ => none) = _
      rw [underlyingOpt_lawful R o ov R' q hq, hrest]
      rfl
    | input req v =>
      show (match underlyingEventsOpt R o ov R' evs with
        | some rest => some (Event.input req v :: rest)
        | none => none) = _
      rw [hrest]
      rfl

end Bridge

/-! ## Timestamps, under the local adapter hypotheses -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Recorded logical answers are T_{i+2} values**: with adapted answers, a logical rotor answer is the T_{i+2}
rotor of its cell and a logical visitedness answer the T_{i+2} flag. -/
theorem logicalAnswer_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') (hA : AnswersAdapted R o ov R' ts h) :
    ∀ q ∈ ts, (∃ x r, q = .rotor x r ∧ ¬ R'.Material x ∧ r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
      (∃ u b, q = .vis u b ∧ ¬ R'.erase.NDom u ∧ b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) := by
  intro q hq
  have hans := hA q hq
  cases q with
  | rotor x r =>
    left
    refine ⟨x, r, rfl, h _ hq, ?_⟩
    have h1 : rotorAdapter R o R' ⟨x, h _ hq⟩ = r := (OracleAnswer.rotor.inj hans).symm
    rw [← h1]
    exact rotorAdapter_correct hR hb o ho R' ⟨x, h _ hq⟩
  | vis u b =>
    right
    refine ⟨u, b, rfl, h _ hq, ?_⟩
    have h1 : visAdapter R ov R' ⟨u, h _ hq⟩ = b := (OracleAnswer.vis.inj hans).symm
    rw [← h1]
    exact visAdapter_correct hR hb ov hov R' ⟨u, h _ hq⟩

/-- **Underlying answers are T_i values that are also T_{i+2} values** (the untouchedness and two-lap
identities, through the adapters' timestamp results). -/
theorem underlyingList_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') :
    ∀ q ∈ underlyingList R o ov R' ts h,
      (∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
      (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) := by
  rw [underlyingList_eq_eval]
  exact evalRequests_answer_timestamps hR hb o ho ov hov R' _

end Actual

end TurmiteLean.Parity
