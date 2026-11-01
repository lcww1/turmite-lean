import TurmiteLean.Parity.AdapterChains

/-!
# Footprint determinism through a fixed chain of records, and its lift to the generic packet stage

Two ORIGINAL oracle pairs `(o₀, ov₀)` and `(o₂, ov₂)` on the SAME record chain `R₀, Rs`. The first execution's
flattened original-oracle footprint is the ordered translation (`chainUnderlying`, `chainUnderlyingEvents`) of a
transcript or event list recorded at the terminal record with the first chain's terminal oracles.

* **The generic lemma** (`chainUnderlying_det` for transcripts, `chainUnderlyingEvents_det` for event lists).
  Premises: lawfulness at the terminal record; the explicit **logical-answer provenance** premise — every recorded
  terminal question carries the FIRST chain's terminal oracles' own answer; and agreement of the second original
  pair with every question of the first execution's flattened footprint. Conclusions: the second chain's terminal
  oracles return the recorded logical answers at every recorded question (agreement on the terminal logical
  answers), and the second execution's translated footprint equals the first's. The proof derives the agreement
  successively through the levels, from the root upward: at each level the reviewed single-level transport
  (`agrees_of_underlying`, `agreesEvents_of_underlying`), with the provenance of the intermediate transcript
  DERIVED from the adapter operations (`chainUnderlying_agrees_self`), turns agreement on that level's underlying
  questions into agreement of the next level's oracles with that level's logical questions; the reviewed
  single-level determinism (`underlyingList_det`, `underlyingEvents_det`) gives the equal translation. No equality
  of intermediate oracle functions and no agreement at an unqueried cell is assumed or claimed; the agreement at
  every intermediate level is stated explicitly (`chainUnderlying_det_levels`, via `agreesWith_chain_append`).
* **The finite evaluator** of the nested calls is deterministic in the same sense (`chainEvalRequests_det`).
* **The lift to the generic packet stage** (`chainStageRun_det`, `chainStageRun_det_spec`,
  `chainStageRun_det_inputs`, `chainStageRun_det_completed`): for the same finite packet and presentation at the terminal record of any chain,
  agreement of the second original pair with the first execution's FLATTENED footprint gives equal observable
  outcomes (`StageOutcome.forget`) of the stage at the terminal record and equal flattened footprints. The
  provenance premise is DERIVED for the actual `stageRun` (`stageRun_footprint_agrees_self`), and the reviewed
  `stageRun_det` covers every outcome: packet-shape failures (same phase, generated and supplied lengths), pipeline
  stops (same gate) and completed outcomes (same captures, run and assembly). The second execution decodes the
  same packet independently; its decoded inputs are the reviewed transport of the first's.

This is a generic theorem about a stage at the terminal record of an arbitrary chain. It does not construct or run
a third stage after the concrete two-stage composition, and it is not a pipeline iteration.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The generic chain determinism -/

/-- **Footprint determinism through a fixed record chain (transcripts).** With the explicit provenance premise
`hprov` (the recorded terminal answers are the first chain's terminal oracles' own values) and agreement `hu` of a
second ORIGINAL oracle pair with the first execution's flattened original-oracle footprint: the second chain's
terminal oracles agree with every recorded terminal question, and the two translated footprints are equal. -/
theorem chainUnderlying_det : ∀ (Rs : List StoredArcState) (R₀ : StoredArcState)
    (o₀ o₂ : {c : Cell // ¬ R₀.Material c} → Rotor) (ov₀ ov₂ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (ts : List Query) (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs)),
    (∀ q ∈ ts, q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs)) →
    (∀ q ∈ chainUnderlying R₀ o₀ ov₀ Rs ts h, q.AgreesWith R₀ o₂ ov₂) →
    (∀ q ∈ ts, q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs)) ∧
      chainUnderlying R₀ o₂ ov₂ Rs ts h = chainUnderlying R₀ o₀ ov₀ Rs ts h := by
  intro Rs
  induction Rs with
  | nil => intro R₀ o₀ o₂ ov₀ ov₂ ts h _ hu; exact ⟨hu, rfl⟩
  | cons R₁ rest ih =>
    intro R₀ o₀ o₂ ov₀ ov₂ ts h hprov hu
    -- the first execution's level-1 transcript: lawful at R₁, carrying the level-1 oracles' answers
    have hT := chainUnderlying_lawful R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest ts h
    have hself := chainUnderlying_agrees_self R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest ts h hprov
    -- agreement at level 1, derived from the root agreement through the reviewed transport
    have hu1 := agrees_of_underlying R₀ o₀ ov₀ R₁ o₂ ov₂ _ hT (answersAdapted_of_agrees R₀ o₀ ov₀ R₁ _ hT hself) hu
    obtain ⟨hterm, heq⟩ := ih R₁ (rotorAdapter R₀ o₀ R₁) (rotorAdapter R₀ o₂ R₁) (visAdapter R₀ ov₀ R₁)
      (visAdapter R₀ ov₂ R₁) ts h hprov hu1
    exact ⟨hterm, (underlyingList_congr R₀ o₂ ov₂ R₁ _ _ heq _ _).trans (underlyingList_det R₀ o₀ ov₀ R₁ o₂ ov₂ _ hT hu)⟩

/-- **Footprint determinism through a fixed record chain (event lists)**, with the explicit provenance premise on
the recorded terminal questions; parity-input events are carried unchanged. -/
theorem chainUnderlyingEvents_det : ∀ (Rs : List StoredArcState) (R₀ : StoredArcState)
    (o₀ o₂ : {c : Cell // ¬ R₀.Material c} → Rotor) (ov₀ ov₂ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs)),
    (∀ q, Event.query q ∈ evs → q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs)) →
    (∀ q, Event.query q ∈ chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h → q.AgreesWith R₀ o₂ ov₂) →
    (∀ q, Event.query q ∈ evs → q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs)) ∧
      chainUnderlyingEvents R₀ o₂ ov₂ Rs evs h = chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h := by
  intro Rs
  induction Rs with
  | nil => intro R₀ o₀ o₂ ov₀ ov₂ evs h _ hu; exact ⟨hu, rfl⟩
  | cons R₁ rest ih =>
    intro R₀ o₀ o₂ ov₀ ov₂ evs h hprov hu
    have hT := chainUnderlyingEvents_lawful R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest evs h
    have hself := chainUnderlyingEvents_agrees_self R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest evs h hprov
    have hu1 := agreesEvents_of_underlying R₀ o₀ ov₀ R₁ o₂ ov₂ _ hT hself hu
    obtain ⟨hterm, heq⟩ := ih R₁ (rotorAdapter R₀ o₀ R₁) (rotorAdapter R₀ o₂ R₁) (visAdapter R₀ ov₀ R₁)
      (visAdapter R₀ ov₂ R₁) evs h hprov hu1
    exact ⟨hterm, (underlyingEvents_congr R₀ o₂ ov₂ R₁ _ _ heq _ _).trans (underlyingEvents_det R₀ o₀ ov₀ R₁ o₂ ov₂ _ hT hu)⟩

/-! ## Agreement at every intermediate level -/

section Levels
variable (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
  (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)

/-- Agreement with the terminal oracles of `c₁ ++ c₂` is agreement with the terminal oracles of `c₂` started at
the terminal record and oracles of `c₁` (the concatenation law, pointwise). -/
theorem agreesWith_chain_append (c₁ c₂ : List StoredArcState) (q : Query) :
    q.AgreesWith (chainRecord R₀ (c₁ ++ c₂)) (chainRotor R₀ o₀ (c₁ ++ c₂)) (chainVis R₀ ov₀ (c₁ ++ c₂)) ↔
      q.AgreesWith (chainRecord (chainRecord R₀ c₁) c₂) (chainRotor (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) c₂)
        (chainVis (chainRecord R₀ c₁) (chainVis R₀ ov₀ c₁) c₂) := by
  have er := chainRecord_append R₀ c₁ c₂
  cases q with
  | rotor x r =>
    constructor
    · intro hq hx₂
      have hx₁ : ¬ (chainRecord R₀ (c₁ ++ c₂)).Material x := by rw [er]; exact hx₂
      exact (chainRotor_append_apply R₀ o₀ c₁ c₂ x hx₁ hx₂).symm.trans (hq hx₁)
    · intro hq hx₁
      have hx₂ : ¬ (chainRecord (chainRecord R₀ c₁) c₂).Material x := by rw [← er]; exact hx₁
      exact (chainRotor_append_apply R₀ o₀ c₁ c₂ x hx₁ hx₂).trans (hq hx₂)
  | vis u b =>
    constructor
    · intro hq hu₂
      have hu₁ : ¬ (chainRecord R₀ (c₁ ++ c₂)).erase.NDom u := by rw [er]; exact hu₂
      exact (chainVis_append_apply R₀ ov₀ c₁ c₂ u hu₁ hu₂).symm.trans (hq hu₁)
    · intro hq hu₁
      have hu₂ : ¬ (chainRecord (chainRecord R₀ c₁) c₂).erase.NDom u := by rw [← er]; exact hu₁
      exact (chainVis_append_apply R₀ ov₀ c₁ c₂ u hu₁ hu₂).trans (hq hu₂)

/-- **Agreement derived at every intermediate level**: under the hypotheses of `chainUnderlying_det` for a chain
split as `c₁ ++ c₂`, the second chain's level oracles at the split record (`chainRotor R₀ o₂ c₁`,
`chainVis R₀ ov₂ c₁`) agree with every question of the first execution's intermediate transcript at that level —
agreement on recorded questions only, not equality of the level oracle functions. -/
theorem chainUnderlying_det_levels (o₂ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₂ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (c₁ c₂ : List StoredArcState) (ts : List Query)
    (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ (c₁ ++ c₂)))
    (h' : ∀ q ∈ ts, q.Lawful (chainRecord (chainRecord R₀ c₁) c₂))
    (hprov : ∀ q ∈ ts, q.AgreesWith (chainRecord R₀ (c₁ ++ c₂)) (chainRotor R₀ o₀ (c₁ ++ c₂)) (chainVis R₀ ov₀ (c₁ ++ c₂)))
    (hu : ∀ q ∈ chainUnderlying R₀ o₀ ov₀ (c₁ ++ c₂) ts h, q.AgreesWith R₀ o₂ ov₂) :
    ∀ q ∈ chainUnderlying (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) c₂ ts h',
      q.AgreesWith (chainRecord R₀ c₁) (chainRotor R₀ o₂ c₁) (chainVis R₀ ov₂ c₁) := by
  have hprov' := fun q hq => (agreesWith_chain_append R₀ o₀ ov₀ c₁ c₂ q).mp (hprov q hq)
  have hT := chainUnderlying_lawful (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) c₂ ts h'
  have hselfT := chainUnderlying_agrees_self (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) c₂ ts h' hprov'
  have e := chainUnderlying_chain_append R₀ o₀ ov₀ c₁ c₂ ts h h'
  have hu' : ∀ q ∈ chainUnderlying R₀ o₀ ov₀ c₁
      (chainUnderlying (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) c₂ ts h') hT,
      q.AgreesWith R₀ o₂ ov₂ := fun q hq => hu q (by rw [e]; exact hq)
  exact (chainUnderlying_det c₁ R₀ o₀ o₂ ov₀ ov₂ _ hT hselfT hu').1

end Levels

/-! ## The finite evaluator is deterministic -/

section Evaluator
variable (R₀ : StoredArcState) (Rs : List StoredArcState)

/-- The logical answers of a request list are the nested closures' values. -/
theorem chainLogical_answers (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (rs : List (OracleRequest (chainRecord R₀ Rs))) :
    (chainLogical R₀ o₀ ov₀ Rs rs).map Query.answer = rs.map (chainEvalRequest R₀ o₀ ov₀ Rs) := by
  unfold chainLogical
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  cases r <;> rfl

/-- Two chains whose terminal oracles agree at every query of one logical transcript produce the same logical
transcript. -/
theorem chainLogical_eq_of_agrees (o₀ o₂ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ ov₂ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (rs : List (OracleRequest (chainRecord R₀ Rs)))
    (hag : ∀ q ∈ chainLogical R₀ o₀ ov₀ Rs rs, q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs)) :
    chainLogical R₀ o₂ ov₂ Rs rs = chainLogical R₀ o₀ ov₀ Rs rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hag (chainLogicalQuery R₀ o₀ ov₀ Rs r) List.mem_cons_self
    have htail := ih (fun q hq => hag q (List.mem_cons_of_mem _ hq))
    show chainLogicalQuery R₀ o₂ ov₂ Rs r :: chainLogical R₀ o₂ ov₂ Rs rs =
      chainLogicalQuery R₀ o₀ ov₀ Rs r :: chainLogical R₀ o₀ ov₀ Rs rs
    rw [htail]
    cases r with
    | rotor c =>
      have e : chainRotor R₀ o₂ Rs c = chainRotor R₀ o₀ Rs c := hr c.property
      show Query.rotor c.val (chainRotor R₀ o₂ Rs c) :: _ = Query.rotor c.val (chainRotor R₀ o₀ Rs c) :: _
      rw [e]
    | vis u =>
      have e : chainVis R₀ ov₂ Rs u = chainVis R₀ ov₀ Rs u := hr u.property
      show Query.vis u.val (chainVis R₀ ov₂ Rs u) :: _ = Query.vis u.val (chainVis R₀ ov₀ Rs u) :: _
      rw [e]

/-- **Determinism of the finite evaluator of the nested adapter calls**: a second original pair agreeing with
every question the first evaluation sends to the original oracles gives the same values and the same questions. -/
theorem chainEvalRequests_det (o₀ o₂ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ ov₂ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (rs : List (OracleRequest (chainRecord R₀ Rs)))
    (hu : ∀ q ∈ (chainEvalRequests R₀ o₀ ov₀ Rs rs).2, q.AgreesWith R₀ o₂ ov₂) :
    chainEvalRequests R₀ o₂ ov₂ Rs rs = chainEvalRequests R₀ o₀ ov₀ Rs rs := by
  have hu' := hu
  rw [chainEvalRequests_snd] at hu'
  obtain ⟨hterm, heq⟩ := chainUnderlying_det Rs R₀ o₀ o₂ ov₀ ov₂ _ _ (chainLogical_agrees R₀ o₀ ov₀ Rs rs) hu'
  have hL := chainLogical_eq_of_agrees R₀ Rs o₀ o₂ ov₀ ov₂ rs hterm
  apply Prod.ext
  · rw [chainEvalRequests_fst, chainEvalRequests_fst, ← chainLogical_answers, ← chainLogical_answers, hL]
  · rw [chainEvalRequests_snd, chainEvalRequests_snd]
    exact (chainUnderlying_congr R₀ o₂ ov₂ Rs _ _ hL _ _).trans heq

end Evaluator

/-! ## The lift to the generic packet stage at the terminal record -/

section StageLift
variable (R₀ : StoredArcState) (o₀ o₂ : {c : Cell // ¬ R₀.Material c} → Rotor)
  (ov₀ ov₂ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (D : List Cell) (pk : InputPacket)

/-- **The packet-stage lift.** For the same finite packet and presentation at the terminal record of a chain: a
second ORIGINAL oracle pair agreeing with every question of the first execution's FLATTENED original-oracle
footprint gives the same observable outcome of the stage — the same branch (completion, the same pipeline stop, or
the same packet-shape failure with the same phase and lengths), captures, run, assembly and logical footprint —
and the same flattened footprint. The provenance premise of the generic lemma is derived from the actual run
(`stageRun_footprint_agrees_self`); the stage determinism is the reviewed `stageRun_det`. -/
theorem chainStageRun_det
    (hu : ∀ q, Event.query q ∈ chainUnderlyingEvents R₀ o₀ ov₀ Rs
        (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).footprint
        (stageRun_footprint_lawful (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk) →
      q.AgreesWith R₀ o₂ ov₂) :
    (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk).forget =
        (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).forget ∧
      chainUnderlyingEvents R₀ o₂ ov₂ Rs (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk).footprint
          (stageRun_footprint_lawful (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk) =
        chainUnderlyingEvents R₀ o₀ ov₀ Rs (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).footprint
          (stageRun_footprint_lawful (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk) := by
  obtain ⟨hterm, heq⟩ := chainUnderlyingEvents_det Rs R₀ o₀ o₂ ov₀ ov₂ _ _
    (stageRun_footprint_agrees_self (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk) hu
  have hdet := stageRun_det (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₀ Rs)
    (chainVis R₀ ov₂ Rs) pk hterm
  refine ⟨hdet, ?_⟩
  have hF : (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk).footprint =
      (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).footprint := by
    rw [← StageOutcome.footprint_forget, hdet, StageOutcome.footprint_forget]
  exact (chainUnderlyingEvents_congr R₀ o₂ ov₂ Rs _ _ hF _ _).trans heq

/-- **The lift, observable pieces one by one**: equal logical footprints, reviewed results, assemblies,
interpreted states, packet-shape failure information and pipeline stops at the terminal record. -/
theorem chainStageRun_det_spec
    (hu : ∀ q, Event.query q ∈ chainUnderlyingEvents R₀ o₀ ov₀ Rs
        (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).footprint
        (stageRun_footprint_lawful (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk) →
      q.AgreesWith R₀ o₂ ov₂) :
    (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk).footprint =
        (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).footprint ∧
      (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk).result =
        (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).result ∧
      (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk).assembly =
        (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).assembly ∧
      (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk).state =
        (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).state ∧
      (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk).shapeFailure =
        (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).shapeFailure ∧
      (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk).pipelineStop =
        (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).pipelineStop := by
  obtain ⟨hterm, _⟩ := chainUnderlyingEvents_det Rs R₀ o₀ o₂ ov₀ ov₂ _ _
    (stageRun_footprint_agrees_self (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk) hu
  exact stageRun_det_spec (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₀ Rs)
    (chainVis R₀ ov₂ Rs) pk hterm

/-- **Completed outcomes, explicitly**: when the first execution at the terminal record completes with captures
`c`, run `res` and assembly `asm`, the second execution completes with the SAME captures, run and assembly (its own
decoded inputs; see `chainStageRun_det_inputs`). Shape failures and pipeline stops are matched by
`chainStageRun_det_spec`. -/
theorem chainStageRun_det_completed
    (hu : ∀ q, Event.query q ∈ chainUnderlyingEvents R₀ o₀ ov₀ Rs
        (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).footprint
        (stageRun_footprint_lawful (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk) →
      q.AgreesWith R₀ o₂ ov₂)
    (s : StageInputs (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs)) (c : Capture11)
    (res : Node11Result) (asm : TargetOutput (chainRecord R₀ Rs) D)
    (h1 : stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk = .completed s c res asm) :
    ∃ s', stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk = .completed s' c res asm := by
  have hf := (chainStageRun_det R₀ o₀ o₂ ov₀ ov₂ Rs D pk hu).1
  rw [h1] at hf
  exact StageOutcome.forget_eq_completed hf

/-- **The independently decoded inputs are the reviewed transport**: when the first execution at the terminal
record decodes `s`, the second execution, decoding the SAME packet against its own generated domains, decodes the
reviewed explicit transport of `s` — derived from the flattened-footprint agreement, not assumed. -/
theorem chainStageRun_det_inputs
    (s : StageInputs (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs))
    (hs : (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).decoded = some s)
    (hu : ∀ q, Event.query q ∈ chainUnderlyingEvents R₀ o₀ ov₀ Rs
        (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).footprint
        (stageRun_footprint_lawful (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk) →
      q.AgreesWith R₀ o₂ ov₂) :
    ∃ hu' : (∀ q, Event.query q ∈ s.chronological →
        q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs)),
      (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) pk).decoded =
        some (s.transportAlong (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) hu') := by
  obtain ⟨hterm, _⟩ := chainUnderlyingEvents_det Rs R₀ o₀ o₂ ov₀ ov₂ _ _
    (stageRun_footprint_agrees_self (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk) hu
  obtain ⟨_, _, _, _, hfp⟩ := stageRun_decoded_spec (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk s hs
  have hu' : ∀ q, Event.query q ∈ s.chronological →
      q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₂ Rs) :=
    fun q hq => hterm q (by rw [hfp]; exact hq)
  exact ⟨hu', stageRun_det_inputs (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainRotor R₀ o₂ Rs) (chainVis R₀ ov₀ Rs)
    (chainVis R₀ ov₂ Rs) pk s hs hu'⟩

end StageLift

end TurmiteLean.Parity
