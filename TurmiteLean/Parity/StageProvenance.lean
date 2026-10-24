import TurmiteLean.Parity.AdaptedInterfaceClosure

/-!
# Logical-answer provenance of every query source of the reviewed pipeline, and the transport of agreement
from underlying to logical footprints

A stage of the reviewed pipeline (nodes (5)–(11)) at a record R with oracles `o`, `ov` asks questions in five
places: the node-(5) companion tracing (`lookupTile2Q` through `traceCompanion`/`foldSites`, read by node (6)),
the two schedule preparations and the two completed parity folds (`traceDQ` through `traceDX`/`foldDX`), the
node-(9) fossil tracing (`lookupTile3Q` through `traceFossil`/`foldFossils`) and the node-(10) visitedness
recovery (`visited2Q` through `visTable`). Node (8), the hand-off and the target assembly ask nothing.

* **Provenance from the executions** — a generic fact about the reviewed instrumentation, for ANY record and
  oracles: every recorded question carries the answer of the oracle that produced it. Proved source by source
  from the lookups themselves (`lookupTile2Q_agrees_self`, `lookupTile3Q_agrees_self`, `visited2Q_agrees_self`,
  and the reviewed `traceDQ_agrees_self`), lifted through the traversals and folds (`traceCompanion_agrees_self`,
  `foldSites_agrees_self`, `traceFossil_agrees_self`, `foldFossils_agrees_self`, `visTable_agrees_self`,
  `foldDX_events_agrees_self` — inputs included: every recorded input carries the answer function's value) and
  through the pipeline's own branches (`node6Q_agrees_self`, `node9_transcript_agrees_self`,
  `node10_transcript_agrees_self`, `node7Run_events_agrees_self`, `node11Run_events_agrees_self`), to the WHOLE
  chronological transcript (`node9Chronological_agrees_self`, `node10Chronological_agrees_self`,
  `node11Chronological_agrees_self`). No recorded-answer consistency is assumed anywhere.
* **Containment**: every recorded event of every phase lies in the chronological transcript — the node-(6)
  questions, both preparations, both completed folds (on a failed branch the fold has no event at all), the
  node-(9) and node-(10) questions (`node6Q_mem_chronological`, …, `compressedFold11_mem_chronological`).
* **Agreement transport, event level** (`agreesEvents_of_underlying`): at a NEW record R′ answered by the
  re-entry adapters of the original record, a second original oracle pair agreeing with every UNDERLYING question
  of an event list agrees, as adapted oracles, with every LOGICAL question of the list — provided the logical
  questions carry the adapters' own answers (the provenance above). Built on the reviewed single-request
  determinism of the adapters (`query_agrees_of_underlying`); the origin of every underlying question is one
  logical question of the list (`underlyingEvents_query_origin`, `underlyingEvents_query_mem`). The logical
  answers are then the adapters' values (`answersAdapted_of_events`), hence T_{i+2} values
  (`logicalEvents_timestamps`), and every underlying answer is a T_i value reconciled to the T_{i+2} value through
  the untouchedness or the two-lap visitedness identity (`underlyingEvents_timestamps`) — under the LOCAL adapter
  hypotheses only.
-/

namespace TurmiteLean.Parity
open Classical

theorem query_mem_of_mem_map (qs : List Query) (q : Query) (h : Event.query q ∈ qs.map Event.query) : q ∈ qs := by
  obtain ⟨q', hq', heq⟩ := List.mem_map.mp h
  rw [← Event.query.inj heq]
  exact hq'

/-! ## Provenance of every query source, from the executions -/

section SelfAgreement
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-! ### Companion tracing (node (5), read by node (6)) -/

theorem lookupTile2Q_agrees_self (x : Cell) : ∀ q ∈ (lookupTile2Q R o x).2, q.AgreesWith R o ov := by
  by_cases h : R.Material x
  · rw [lookupTile2Q_snd_material R o x h]
    intro q hq
    cases hq
  · rw [lookupTile2Q_snd_oracle R o x h]
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    intro _
    rfl

theorem normalise2Q_agrees_self (p : LatticeHalfEdge) : ∀ q ∈ (normalise2Q R o p).2, q.AgreesWith R o ov := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise2Q_of_entry R o p h]
    intro q hq
    cases hq
  · rw [normalise2Q_of_exit R o p h]
    exact lookupTile2Q_agrees_self R o ov p.cell

theorem transcriptPrefix_agrees_self (e : LatticeHalfEdge) (m : Nat) : ∀ q ∈ transcriptPrefix R o e m, q.AgreesWith R o ov := by
  intro q hq
  obtain ⟨n, _, hq'⟩ := (transcriptPrefix_mem R o e m q).mp hq
  exact lookupTile2Q_agrees_self R o ov _ q hq'

theorem traverse2From_agrees_self (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) :
    ∀ q ∈ (traverse2From R o e₀ fuel e path).transcript, q.AgreesWith R o ov := by
  obtain ⟨m, _, htr, _⟩ := traverse2From_exact R o e₀ fuel e path
  rw [htr]
  exact transcriptPrefix_agrees_self R o ov e m

/-- **Companion tracing records the rotor oracle's own answers.** -/
theorem traceCompanion_agrees_self (p₀ : LatticeHalfEdge) (fuel : Nat) :
    ∀ q ∈ (traceCompanion R o p₀ fuel).transcript, q.AgreesWith R o ov := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact normalise2Q_agrees_self R o ov p₀ q h
  · exact traverse2From_agrees_self R o ov _ fuel _ [] q h

theorem foldSites_agrees_self (sites : List (Cell × Side)) (b : Fin sites.length → Nat) :
    ∀ q ∈ SiteReceipt.combined (foldSites R o sites b), q.AgreesWith R o ov := by
  intro q hq
  obtain ⟨rc, hrc, hq'⟩ := (foldSites_combined_mem R o sites b q).mp hq
  obtain ⟨_, hres, _⟩ := foldSites_mem R o sites b rc hrc
  rw [hres] at hq'
  exact traceCompanion_agrees_self R o ov _ _ q hq'

theorem node6Executed_agrees_self (D : List Cell) (b : Fin (siteListOf R D).length → Nat) :
    ∀ q ∈ node6Executed R D o b, q.AgreesWith R o ov := by
  by_cases h : (reconstructGamma R D).outcome = .closed
  · rw [node6Executed_of_closed R D o b h]
    exact foldSites_agrees_self R o ov _ b
  · rw [node6Executed_of_not_closed R D o b h]
    intro q hq
    cases hq

/-- **The node-(6) executed transcript (the node-(5) questions) carries the oracle's own answers.** -/
theorem node6Q_agrees_self (D : List Cell) (b : Fin (siteListOf R D).length → Nat) :
    ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o ov :=
  node6Executed_agrees_self R o ov D b

/-! ### Fossil tracing (node (9)) -/

theorem lookupTile3Q_agrees_self (D : List Cell) (l : List StoredArc) (x : Cell) :
    ∀ q ∈ (lookupTile3Q R D l o x).2, q.AgreesWith R o ov := by
  intro q hq
  obtain ⟨_, _, rfl⟩ := lookupTile3Q_rotorOnly R D l o x q hq
  intro _
  rfl

theorem normalise3Q_agrees_self (D : List Cell) (l : List StoredArc) (p : LatticeHalfEdge) :
    ∀ q ∈ (normalise3Q R D l o p).2, q.AgreesWith R o ov := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise3Q_of_entry R D l o p h]
    intro q hq
    cases hq
  · rw [normalise3Q_of_exit R D l o p h]
    exact lookupTile3Q_agrees_self R o ov D l p.cell

theorem transcriptPrefix3_agrees_self (D : List Cell) (l : List StoredArc) (e : LatticeHalfEdge) (m : Nat) :
    ∀ q ∈ transcriptPrefix3 R D l o e m, q.AgreesWith R o ov := by
  intro q hq
  obtain ⟨n, _, hq'⟩ := (transcriptPrefix3_mem R D l o e m q).mp hq
  exact lookupTile3Q_agrees_self R o ov D l _ q hq'

theorem traverse3From_agrees_self (D : List Cell) (l : List StoredArc) (e₀ : LatticeHalfEdge) (fuel : Nat)
    (e : LatticeHalfEdge) (path : List Visit) : ∀ q ∈ (traverse3From R D l o e₀ fuel e path).transcript, q.AgreesWith R o ov := by
  obtain ⟨m, _, htr, _⟩ := traverse3From_exact R D l o e₀ fuel e path
  rw [htr]
  exact transcriptPrefix3_agrees_self R o ov D l e m

/-- **Fossil tracing records the rotor oracle's own answers.** -/
theorem traceFossil_agrees_self (D : List Cell) (l : List StoredArc) (p₀ : LatticeHalfEdge) (fuel : Nat) :
    ∀ q ∈ (traceFossil R D l o p₀ fuel).transcript, q.AgreesWith R o ov := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact normalise3Q_agrees_self R o ov D l p₀ q h
  · exact traverse3From_agrees_self R o ov D l _ fuel _ [] q h

theorem foldFossils_agrees_self (D : List Cell) (l : List StoredArc) (sites : List (Cell × Side)) (b9 : Fin sites.length → Nat) :
    ∀ q ∈ SiteReceipt.combined (foldFossils R D l o sites b9), q.AgreesWith R o ov := by
  intro q hq
  obtain ⟨rc, hrc, hq'⟩ := (foldFossils_combined_mem R D l o sites b9 q).mp hq
  obtain ⟨_, hres, _⟩ := foldFossils_mem R D l o sites b9 rc hrc
  rw [hres] at hq'
  exact traceFossil_agrees_self R o ov D l _ _ q hq'

/-- **The node-(9) transcript carries the oracle's own answers**, on both branches (a skip asks nothing). -/
theorem node9_transcript_agrees_self (D : List Cell) (out : Node8Output) (b9 : Fin out.sites.length → Nat) :
    ∀ q ∈ (node9 R D o out b9).transcript, q.AgreesWith R o ov := by
  cases hc : out.isComplete
  · rw [node9_transcript_skipped R D o out hc b9]
    intro q hq
    cases hq
  · rw [node9_transcript_complete R D o out hc b9]
    exact foldFossils_agrees_self R o ov D out.bundle out.sites b9

/-! ### Visitedness recovery (node (10)) -/

theorem visited2Q_agrees_self (u : Cell) : ∀ q ∈ (visited2Q R ov u).2, q.AgreesWith R o ov := by
  intro q hq
  obtain ⟨_, _, rfl⟩ := visited2Q_visOnly R ov u q hq
  intro _
  rfl

theorem visTable_agrees_self (dom : List Cell) : ∀ q ∈ (visTable R ov dom).2, q.AgreesWith R o ov := by
  intro q hq
  obtain ⟨_, _, _, _, rfl⟩ := visTable_query_cells R ov dom q hq
  intro _
  rfl

/-- **The node-(10) transcript carries the visitedness oracle's own answers**, on both branches. -/
theorem node10_transcript_agrees_self (D : List Cell) (out9 : Node9Output) :
    ∀ q ∈ (node10 R D ov out9).transcript, q.AgreesWith R o ov := by
  rw [node10_transcript_eq]
  exact visTable_agrees_self R o ov _

/-! ### The schedule preparations and the completed parity folds (nodes (7) and (11)) -/

/-- **A completed step records the oracles' own answers and the answer function's own inputs.** -/
theorem traceDX_events_agrees_self (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) :
    ∀ ev ∈ (traceDX R o ov a ctx c fuel).events, ev.AgreesWith R o ov a := by
  intro ev hev
  cases ev with
  | query q =>
    rw [CompletedD.mem_events_query, traceDX_transcript] at hev
    exact traceDQ_agrees_self R o ov ctx c fuel q hev
  | input req v =>
    rw [CompletedD.mem_events_input] at hev
    exact (traceDX_input_some R o ov a ctx c fuel req v hev).2.2.2.symm

/-- **The completed fold records the oracles' own answers and the answer function's own inputs**, at every
receipt, through the threaded caches. -/
theorem foldDX_events_agrees_self (a : ParityRequest → Parity) :
    ∀ (items : List (DecisionContext × Nat)) (c : CurveCache), ∀ ev ∈ (foldDX R o ov a items c).2.2, ev.AgreesWith R o ov a := by
  intro items
  induction items with
  | nil => intro c ev h; cases h
  | cons x rest ih =>
    intro c ev h
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons] at h
    rcases List.mem_append.mp h with h | h
    · exact traceDX_events_agrees_self R o ov a ctx c fuel ev h
    · exact ih _ ev h

/-- The dummy preparation's questions carry the oracles' own answers. -/
theorem prepFootprint_agrees_self (items : List (DecisionContext × Nat)) :
    ∀ q, Event.query q ∈ prepFootprint R o ov items → q.AgreesWith R o ov :=
  fun q h => foldDX_events_agrees_self R o ov dummyAnswer items CurveCache.empty (.query q) h

/-- The compressed interface's events carry the oracles' answers and the decoded expanded coordinates. -/
theorem compressedFold_agrees_self (items : List (DecisionContext × Nat)) (w : Fin (cdim (scheduleD R o ov items)) → Parity) :
    ∀ ev ∈ (compressedFold R o ov items w).2.2,
      ev.AgreesWith R o ov (decode (scheduleD R o ov items) (expand (scheduleD R o ov items) w)) :=
  foldDX_events_agrees_self R o ov _ items CurveCache.empty

theorem node7Run_events_agrees_self (D : List Cell) (b : Fin (siteListOf R D).length → Nat)
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity) :
    ∀ ev ∈ (node7Run R D o b ov b7 w).events,
      ev.AgreesWith R o ov (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w)) := by
  intro ev hev
  cases hr : node7Run R D o b ov b7 w with
  | failed _ =>
    rw [hr] at hev
    cases hev
  | processed prep fold par =>
    rw [hr] at hev
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := node7Run_processed_shape R D o b ov b7 w prep fold par hr
    exact compressedFold_agrees_self R o ov _ w ev hev

theorem node11Run_events_agrees_self (D : List Cell) (out10 : Node10Output) (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node11Items R D out10 b11))) → Parity) :
    ∀ ev ∈ (node11Run R D o ov out10 b11 w).events,
      ev.AgreesWith R o ov (decode (scheduleD R o ov (node11Items R D out10 b11)) (expand (scheduleD R o ov (node11Items R D out10 b11)) w)) := by
  intro ev hev
  cases hp : node11Prepare R D out10 with
  | ready src r rs9 dom ctxs =>
    rw [node11Run_ready R D o ov out10 b11 w src r rs9 dom ctxs hp] at hev
    exact compressedFold_agrees_self R o ov _ w ev hev
  | notReady src =>
    rw [node11Run_failed R D o ov out10 b11 w (by rw [hp]; rfl)] at hev
    cases hev

/-! ### The whole chronological transcript of a stage -/

section Chronological
variable (D : List Cell) (b : Fin (siteListOf R D).length → Nat) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
  (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
  (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
  (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)

theorem node9Chronological_agrees_self :
    ∀ q, Event.query q ∈ node9Chronological R D o b ov b7 w b9 → q.AgreesWith R o ov := by
  intro q hq
  unfold node9Chronological at hq
  rcases List.mem_append.mp hq with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact node6Q_agrees_self R o ov D b q (query_mem_of_mem_map _ q h)
      · exact prepFootprint_agrees_self R o ov _ q h
    · exact node7Run_events_agrees_self R o ov D b b7 w (.query q) h
  · exact node9_transcript_agrees_self R o ov D _ b9 q (query_mem_of_mem_map _ q h)

theorem node10Chronological_agrees_self :
    ∀ q, Event.query q ∈ node10Chronological R D o b ov b7 w b9 → q.AgreesWith R o ov := by
  intro q hq
  unfold node10Chronological at hq
  rcases List.mem_append.mp hq with h | h
  · exact node9Chronological_agrees_self R o ov D b b7 w b9 q h
  · exact node10_transcript_agrees_self R o ov D _ q (query_mem_of_mem_map _ q h)

/-- **Logical-answer provenance of a whole stage**: every question of the chronological transcript — companion
tracing, both preparations, both completed folds, fossil tracing, visitedness recovery — carries the answer of
the oracle that produced it. Derived from the executions; no premise. -/
theorem node11Chronological_agrees_self :
    ∀ q, Event.query q ∈ node11Chronological R D o b ov b7 w b9 b11 w11 → q.AgreesWith R o ov := by
  intro q hq
  unfold node11Chronological at hq
  rcases List.mem_append.mp hq with h | h
  · rcases List.mem_append.mp h with h | h
    · exact node10Chronological_agrees_self R o ov D b b7 w b9 q h
    · exact prepFootprint_agrees_self R o ov _ q h
  · exact node11Run_events_agrees_self R o ov D _ b11 w11 (.query q) h

/-! ### Containment of every phase in the chronological transcript -/

theorem node6Q_mem_chronological (q : Query) (h : q ∈ (node6Q R D o b).2) :
    Event.query q ∈ node11Chronological R D o b ov b7 w b9 b11 w11 := by
  unfold node11Chronological node10Chronological node9Chronological
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨q, h, rfl⟩

theorem prep7_mem_chronological (ev : Event) (h : ev ∈ node7PrepFootprint R D o b ov b7) :
    ev ∈ node11Chronological R D o b ov b7 w b9 b11 w11 := by
  unfold node11Chronological node10Chronological node9Chronological
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact h

theorem foldDX_events_of_nil (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (h : items = []) : (foldDX R o ov a items c).2.2 = [] := by
  subst h
  rfl

/-- The node-(7) completed fold's events lie in the run's events: on a failed branch the item list is empty and
the fold has no event. -/
theorem compressedFold7_mem_run (ev : Event) (h : ev ∈ (compressedFold R o ov (node7Items R D o b b7) w).2.2) :
    ev ∈ (node7Run R D o b ov b7 w).events := by
  cases hp : node7Prepare R D o b with
  | ready l rs r ctxs =>
    rw [node7Run_ready R D o b ov b7 w l rs r ctxs hp]
    exact h
  | prefixIncomplete out =>
    have hnil := foldDX_events_of_nil R o ov
      (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))
      (node7Items R D o b b7) CurveCache.empty (node7Items_not_ready R D o b b7 (by rw [hp]; rfl))
    have h' : ev ∈ (foldDX R o ov
      (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))
      (node7Items R D o b b7) CurveCache.empty).2.2 := h
    rw [hnil] at h'
    cases h'
  | companionIncomplete rs =>
    have hnil := foldDX_events_of_nil R o ov
      (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))
      (node7Items R D o b b7) CurveCache.empty (node7Items_not_ready R D o b b7 (by rw [hp]; rfl))
    have h' : ev ∈ (foldDX R o ov
      (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))
      (node7Items R D o b b7) CurveCache.empty).2.2 := h
    rw [hnil] at h'
    cases h'
  | replayIncomplete l rs r =>
    have hnil := foldDX_events_of_nil R o ov
      (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))
      (node7Items R D o b b7) CurveCache.empty (node7Items_not_ready R D o b b7 (by rw [hp]; rfl))
    have h' : ev ∈ (foldDX R o ov
      (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))
      (node7Items R D o b b7) CurveCache.empty).2.2 := h
    rw [hnil] at h'
    cases h'

theorem compressedFold7_mem_chronological (ev : Event) (h : ev ∈ (compressedFold R o ov (node7Items R D o b b7) w).2.2) :
    ev ∈ node11Chronological R D o b ov b7 w b9 b11 w11 := by
  have hr := compressedFold7_mem_run R o ov D b b7 w ev h
  unfold node11Chronological node10Chronological node9Chronological
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact hr

theorem node9_mem_chronological (q : Query) (h : q ∈ (node9Run R D o b ov b7 w b9).transcript) :
    Event.query q ∈ node11Chronological R D o b ov b7 w b9 b11 w11 := by
  unfold node11Chronological node10Chronological node9Chronological
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨q, h, rfl⟩

theorem node10_mem_chronological (q : Query) (h : q ∈ (node10Run R D o b ov b7 w b9).transcript) :
    Event.query q ∈ node11Chronological R D o b ov b7 w b9 b11 w11 := by
  unfold node11Chronological node10Chronological
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨q, h, rfl⟩

theorem prep11_mem_chronological (ev : Event)
    (h : ev ∈ node11PrepFootprint R D o ov (node10Run R D o b ov b7 w b9) b11) :
    ev ∈ node11Chronological R D o b ov b7 w b9 b11 w11 := by
  unfold node11Chronological
  apply List.mem_append_left
  apply List.mem_append_right
  exact h

/-- The node-(11) completed fold's events lie in the run's events (none on a failed branch). -/
theorem compressedFold11_mem_run (out10 : Node10Output) (b11' : Fin (node11ContextsOf R D out10).length → Nat)
    (w' : Fin (cdim (scheduleD R o ov (node11Items R D out10 b11'))) → Parity) (ev : Event)
    (h : ev ∈ (compressedFold R o ov (node11Items R D out10 b11') w').2.2) :
    ev ∈ (node11Run R D o ov out10 b11' w').events := by
  cases hp : node11Prepare R D out10 with
  | ready src r rs9 dom ctxs =>
    rw [node11Run_ready R D o ov out10 b11' w' src r rs9 dom ctxs hp]
    exact h
  | notReady src =>
    have hnil := foldDX_events_of_nil R o ov
      (decode (scheduleD R o ov (node11Items R D out10 b11')) (expand (scheduleD R o ov (node11Items R D out10 b11')) w'))
      (node11Items R D out10 b11') CurveCache.empty (node11Items_not_ready R D out10 b11' (by rw [hp]; rfl))
    have h' : ev ∈ (foldDX R o ov
      (decode (scheduleD R o ov (node11Items R D out10 b11')) (expand (scheduleD R o ov (node11Items R D out10 b11')) w'))
      (node11Items R D out10 b11') CurveCache.empty).2.2 := h
    rw [hnil] at h'
    cases h'

theorem compressedFold11_mem_chronological (ev : Event)
    (h : ev ∈ (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).2.2) :
    ev ∈ node11Chronological R D o b ov b7 w b9 b11 w11 := by
  have hr := compressedFold11_mem_run R o ov D _ b11 w11 ev h
  unfold node11Chronological
  apply List.mem_append_right
  exact hr

end Chronological

end SelfAgreement

/-! ## Transport from underlying to logical footprints -/

section Transport
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-- **The origin of an underlying question**: one logical question of the list, whose adapter call asked it. -/
theorem underlyingEvents_query_origin (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') (q' : Query)
    (hq' : Event.query q' ∈ underlyingEvents R o ov R' evs h) :
    ∃ q, ∃ hq : Event.query q ∈ evs, q' ∈ underlyingOf R o ov R' q (h _ hq) := by
  induction evs with
  | nil => cases hq'
  | cons e evs ih =>
    cases e with
    | query q =>
      rw [underlyingEvents_query, List.mem_append] at hq'
      rcases hq' with hq' | hq'
      · obtain ⟨q'', hq'', heq⟩ := List.mem_map.mp hq'
        rw [← Event.query.inj heq]
        exact ⟨q, List.mem_cons_self .., hq''⟩
      · obtain ⟨q₀, hq₀, hmem⟩ := ih (fun ev hev => h ev (List.mem_cons_of_mem _ hev)) hq'
        exact ⟨q₀, List.mem_cons_of_mem _ hq₀, hmem⟩
    | input req v =>
      rw [underlyingEvents_input, List.mem_cons] at hq'
      rcases hq' with hq' | hq'
      · cases hq'
      · obtain ⟨q₀, hq₀, hmem⟩ := ih (fun ev hev => h ev (List.mem_cons_of_mem _ hev)) hq'
        exact ⟨q₀, List.mem_cons_of_mem _ hq₀, hmem⟩

/-- Conversely every underlying question of a logical question of the list is in the translation. -/
theorem underlyingEvents_query_mem (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') (q : Query)
    (hq : Event.query q ∈ evs) (q' : Query) (hq' : q' ∈ underlyingOf R o ov R' q (h _ hq)) :
    Event.query q' ∈ underlyingEvents R o ov R' evs h := by
  induction evs with
  | nil => cases hq
  | cons e evs ih =>
    cases e with
    | query p =>
      rw [underlyingEvents_query, List.mem_append]
      rcases List.mem_cons.mp hq with heq | hmem
      · have hqp : q = p := Event.query.inj heq
        subst hqp
        exact Or.inl (List.mem_map.mpr ⟨q', hq', rfl⟩)
      · exact Or.inr (ih _ hmem hq')
    | input req v =>
      rw [underlyingEvents_input, List.mem_cons]
      rcases List.mem_cons.mp hq with heq | hmem
      · cases heq
      · exact Or.inr (ih _ hmem hq')

/-- **One logical question**: if it carries the adapters' own answer and a second original oracle pair agrees with
its underlying questions, the second pair's adapters return the recorded answer. -/
theorem query_agrees_of_underlying (o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (q : Query) (hl : q.Lawful R') (hself : q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R'))
    (hu : ∀ q' ∈ underlyingOf R o ov R' q hl, q'.AgreesWith R o₂ ov₂) :
    q.AgreesWith R' (rotorAdapter R o₂ R') (visAdapter R ov₂ R') := by
  cases q with
  | rotor x r =>
    intro hx
    have hdet := rotorAdapterQ_det R o R' o₂ ⟨x, hx⟩
      (fun q' hq' => Query.agreesRotor_of_agreesWith R o₂ ov₂ q' (hu q' hq'))
    have h1 : rotorAdapter R o₂ R' ⟨x, hx⟩ = rotorAdapter R o R' ⟨x, hx⟩ := by
      rw [← rotorAdapterQ_fst, ← rotorAdapterQ_fst, hdet]
    exact h1.trans (hself hx)
  | vis u b =>
    intro hn
    have hdet := visAdapterQ_det R ov R' ov₂ ⟨u, hn⟩
      (fun q' hq' => Query.agreesVis_of_agreesWith R o₂ ov₂ q' (hu q' hq'))
    have h1 : visAdapter R ov₂ R' ⟨u, hn⟩ = visAdapter R ov R' ⟨u, hn⟩ := by
      rw [← visAdapterQ_fst, ← visAdapterQ_fst, hdet]
    exact h1.trans (hself hn)

/-- **Agreement transport for an event list**: with every logical question carrying the adapters' own answer,
agreement of a second original oracle pair with every UNDERLYING question gives agreement of its adapters with
every LOGICAL question. No agreement at unqueried cells is assumed. -/
theorem agreesEvents_of_underlying (o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R')
    (hself : ∀ q, Event.query q ∈ evs → q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R'))
    (hu : ∀ q, Event.query q ∈ underlyingEvents R o ov R' evs h → q.AgreesWith R o₂ ov₂) :
    ∀ q, Event.query q ∈ evs → q.AgreesWith R' (rotorAdapter R o₂ R') (visAdapter R ov₂ R') := by
  intro q hq
  exact query_agrees_of_underlying R o ov R' o₂ ov₂ q (h _ hq) (hself q hq)
    (fun q' hq' => hu q' (underlyingEvents_query_mem R o ov R' evs h q hq q' hq'))

/-- **Answer provenance for an event list**: the recorded logical answers are the adapters' own values. -/
theorem answersAdapted_of_events (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R')
    (hself : ∀ q, Event.query q ∈ evs → q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R')) :
    AnswersAdapted R o ov R' (eventQueries evs) (eventQueries_lawful R' evs h) :=
  answersAdapted_of_agrees R o ov R' _ _ (fun q hq => hself q ((mem_eventQueries evs q).mp hq))

end Transport

section Timestamps
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Logical answers of an adapted event list are T_{i+2} values**, once they carry the adapters' own answers;
local adapter hypotheses only. -/
theorem logicalEvents_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R')
    (hself : ∀ q, Event.query q ∈ evs → q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R')) :
    ∀ q, Event.query q ∈ evs →
      (∃ x r, q = .rotor x r ∧ ¬ R'.Material x ∧ r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
      (∃ u b, q = .vis u b ∧ ¬ R'.erase.NDom u ∧ b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) :=
  fun q hq => logicalAnswer_timestamps hR hb o ho ov hov R' (eventQueries evs) (eventQueries_lawful R' evs h)
    (answersAdapted_of_events R o ov R' evs h hself) q ((mem_eventQueries evs q).mpr hq)

/-- **Underlying answers of a translated event list are T_i values reconciled to T_{i+2}**: a rotor question
outside the ORIGINAL material whose answer is the T_i and the T_{i+2} rotor, or a visitedness question outside
the ORIGINAL dom(N) and off the forced cells whose answer is the T_i and the T_{i+2} flag. -/
theorem underlyingEvents_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') :
    ∀ q', Event.query q' ∈ underlyingEvents R o ov R' evs h →
      (∃ x r, q' = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
      (∃ u v, q' = .vis u v ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) := by
  intro q' hq'
  obtain ⟨q, hq, hmem⟩ := underlyingEvents_query_origin R o ov R' evs h q' hq'
  cases q with
  | rotor x r =>
    obtain ⟨r', rfl, hm, h1, h2⟩ := rotorAdapterQ_answer_timestamps hR hb o ho R' ⟨x, h _ hq⟩ q' hmem
    exact Or.inl ⟨x, r', rfl, hm, h1, h2⟩
  | vis u b =>
    obtain ⟨v, rfl, hn, hf, h1, h2⟩ := visAdapterQ_answer_timestamps hR hb ov hov R' ⟨u, h _ hq⟩ q' hmem
    exact Or.inr ⟨u, v, rfl, hn, hf, h1, h2⟩

end Timestamps

end TurmiteLean.Parity
