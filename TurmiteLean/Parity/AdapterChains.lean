import TurmiteLean.Parity.TwoStagePackets

/-!
# Finite chains of the reviewed re-entry adapters: the chain, its ordered translation to the original oracles,
and a finite evaluator of the nested adapter calls

A chain starts at the ORIGINAL record `R₀` with its ORIGINAL restricted oracles `o₀` (rotor, outside
`R₀.Material`) and `ov₀` (visitedness, outside `R₀.erase.NDom`), and lists the successive NEW records
`Rs = [R₁, …, R_k]` explicitly; its depth is `k = Rs.length`. The oracles of level j are the reviewed adapters
OF the oracles of level j − 1 — never a direct adapter of `R₀` — so the terminal oracles of `[R′, R″]` are
literally the nested `rotorAdapter R′ (rotorAdapter R₀ o₀ R′) R″` and `visAdapter R′ (visAdapter R₀ ov₀ R′) R″`
(`chainRotor_pair`, `chainVis_pair`).

* **The chain** (`chainRecord`, `chainRotor`, `chainVis`, `chainLevel`): the terminal record (oracle-free: the
  root for the empty chain, the last record otherwise), the terminal oracles by recursion from the root
  (`chainRotor_cons`, `chainVis_cons`), and the record at every level (`chainLevel_zero`,
  `chainLevel_length`, `chainLevel_succ`: level j + 1 is the j-th listed record). Depth zero is the root itself
  (`chainRotor_nil`, `chainVis_nil`); depth one is the reviewed re-entry adapter (`chainRotor_single`,
  `chainVis_single`) and, at an assembled record, the reviewed hand-off (`chainRecord_handoff`,
  `chainRotor_handoff`, `chainVis_handoff`). Extending a chain by one record applies the reviewed adapter to the
  previous terminal oracles (`chainRotor_snoc_apply`, `chainVis_snoc_apply`) and chains concatenate
  (`chainRecord_append`, `chainRotor_append_apply`, `chainVis_append_apply`). No operational definition takes a
  start, a return index, an actual history, a correctness certificate or a supplied-input callback. The
  evaluation lemmas `chainRotor_apply_external` and `chainVis_apply_external` (separately justified) say what
  the nested closures return at a cell outside every record's domain; they characterise the nested definition
  there and do not replace it.
* **Ordered translation** (`chainUnderlying` for logical transcripts, `chainUnderlyingEvents` for event lists,
  `chainUnderlyingSegments` for caller-segmented footprints), built only from the reviewed single-level
  translation (`underlyingList`, `underlyingEvents`) and applied to RECORDED data: nothing is run again to
  construct it. **Translation order**: a transcript lawful at the terminal record R_k is translated level by
  level DOWNWARD — first across the link nearest the terminal (R_k to R_{k−1}, answered by the level-(k−1)
  adapters), then R_{k−1} to R_{k−2}, and so on; the link R₁ to R₀ is applied last and its questions are the
  ones sent to the original oracles (`chainUnderlying_link`; `chainUnderlying_chain_append`: through the upper
  chain first, then the lower). Laws: identity (`chainUnderlying_nil`), one-link reduction
  (`chainUnderlying_single`), two links (`chainUnderlying_pair`), chain concatenation, distribution over ordered
  concatenation of transcripts (`chainUnderlying_append`, `chainUnderlying_cons`), no increase in length
  (`chainUnderlying_length_le`), repeated queries translated each time (`chainUnderlying_repeat`); lawfulness at
  the root (`chainUnderlying_lawful`) and at every intermediate level (`chainUnderlying_factor`). Event lists keep
  every parity-input event with its value, in its relative position (`chainUnderlyingEvents_inputs`,
  `mem_chainUnderlyingEvents_input`); caller-supplied stage and phase boundaries are kept
  (`chainUnderlyingEvents_flatten`, `chainUnderlyingSegments_length`); questions recorded before a failure are
  retained in order (`chainUnderlyingEvents_prefix`); a question answered internally by a record produces no
  original-oracle question (`chainUnderlying_rotor_internal`, `chainUnderlying_vis_internal`,
  `chainUnderlying_internal`).
* **Provenance from the adapter operations**: every question of the reviewed single-level translation carries
  the lower oracle's own answer (`underlyingOf_agrees_self`, `underlyingList_agrees_self`,
  `underlyingEvents_agrees_self`), hence every root question of a chain of positive depth carries the original
  oracle's answer (`chainUnderlying_agrees_root`), and of any depth when the terminal transcript carries the
  terminal oracles' answers (`chainUnderlying_agrees_self`). Every root question keeps the cell and the kind of
  its terminal question and lies outside the domain of every level it traversed (`chainUnderlying_passes`).
* **A finite evaluator of the nested adapter calls** (`chainRotorQ`, `chainVisQ`, `chainEvalRequests`): every
  level is the reviewed instrumented adapter with an INSTRUMENTED lower oracle (`nestRotorQ`, `nestVisQ`) —
  answered by the level's record with no question, or forwarded to the level below with that level's
  questions — and the root records the question sent to the original oracle (`rootRotorQ`, `rootVisQ`). At depth
  one it is the reviewed evaluator (`chainEvalRequests_single`). Its values are the nested closures' values
  (`chainEvalRequests_fst`); its transcript is the translation of the logical transcript its requests produce
  (`chainEvalRequests_snd`); hence the translation of a transcript that records the terminal oracles' answers IS
  the evaluator's transcript on its requests, and the evaluator returns exactly the recorded answers
  (`chainUnderlying_eq_eval`, `chainUnderlyingEvents_eq_eval`, `chainEvalRequests_values`). Execution
  faithfulness is a theorem here, not an
  assumption.

Not claimed in this module: correctness at any return (`ChainHistory.lean`), determinism
(`ChainDeterminism.lean`), iteration of the pipeline, a third pipeline stage, joint caches or vectors,
automatic budgets, executable extraction, residual elimination, Addendum 4.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The chain of records and its terminal oracles -/

/-- The terminal record of a chain (oracle-free): the root for the empty chain, the last record otherwise. -/
def chainRecord : StoredArcState → List StoredArcState → StoredArcState
  | R₀, [] => R₀
  | _, R₁ :: rest => chainRecord R₁ rest

/-- The terminal rotor oracle of a chain: the original oracle at depth zero; otherwise the terminal oracle of the
chain from the next record, whose root oracle is the reviewed `rotorAdapter` of the current level. -/
noncomputable def chainRotor : (R₀ : StoredArcState) → ({c : Cell // ¬ R₀.Material c} → Rotor) →
    (Rs : List StoredArcState) → {c : Cell // ¬ (chainRecord R₀ Rs).Material c} → Rotor
  | _, o₀, [] => o₀
  | R₀, o₀, R₁ :: rest => chainRotor R₁ (rotorAdapter R₀ o₀ R₁) rest

/-- The terminal visitedness oracle of a chain, likewise through the reviewed `visAdapter`. -/
noncomputable def chainVis : (R₀ : StoredArcState) → ({u : Cell // ¬ R₀.erase.NDom u} → Bool) →
    (Rs : List StoredArcState) → {u : Cell // ¬ (chainRecord R₀ Rs).erase.NDom u} → Bool
  | _, ov₀, [] => ov₀
  | R₀, ov₀, R₁ :: rest => chainVis R₁ (visAdapter R₀ ov₀ R₁) rest

/-- The record at level `j` of the chain (level 0 the root, level `Rs.length` the terminal record); oracle-free.
The oracles at level `j` are `chainRotor R₀ o₀ (Rs.take j)` and `chainVis R₀ ov₀ (Rs.take j)`. -/
def chainLevel (R₀ : StoredArcState) (Rs : List StoredArcState) (j : Nat) : StoredArcState :=
  chainRecord R₀ (Rs.take j)

section ChainFacts
variable (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
  (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)

theorem chainRecord_nil : chainRecord R₀ [] = R₀ := rfl

theorem chainRecord_cons (R₁ : StoredArcState) (rest : List StoredArcState) :
    chainRecord R₀ (R₁ :: rest) = chainRecord R₁ rest := rfl

theorem chainRecord_single (R₁ : StoredArcState) : chainRecord R₀ [R₁] = R₁ := rfl

theorem chainRecord_pair (R₁ R₂ : StoredArcState) : chainRecord R₀ [R₁, R₂] = R₂ := rfl

/-- **Zero depth**: the terminal oracles are the original ones. -/
theorem chainRotor_nil : chainRotor R₀ o₀ [] = o₀ := rfl

theorem chainVis_nil : chainVis R₀ ov₀ [] = ov₀ := rfl

/-- One step of the recursion from the root: the level-1 oracles are the reviewed adapters of the original
ones. -/
theorem chainRotor_cons (R₁ : StoredArcState) (rest : List StoredArcState) :
    chainRotor R₀ o₀ (R₁ :: rest) = chainRotor R₁ (rotorAdapter R₀ o₀ R₁) rest := rfl

theorem chainVis_cons (R₁ : StoredArcState) (rest : List StoredArcState) :
    chainVis R₀ ov₀ (R₁ :: rest) = chainVis R₁ (visAdapter R₀ ov₀ R₁) rest := rfl

/-- **One depth is the reviewed re-entry adapter.** -/
theorem chainRotor_single (R₁ : StoredArcState) : chainRotor R₀ o₀ [R₁] = rotorAdapter R₀ o₀ R₁ := rfl

theorem chainVis_single (R₁ : StoredArcState) : chainVis R₀ ov₀ [R₁] = visAdapter R₀ ov₀ R₁ := rfl

/-- **Two depths are the nested adapters**, the original oracles innermost. -/
theorem chainRotor_pair (R₁ R₂ : StoredArcState) :
    chainRotor R₀ o₀ [R₁, R₂] = rotorAdapter R₁ (rotorAdapter R₀ o₀ R₁) R₂ := rfl

theorem chainVis_pair (R₁ R₂ : StoredArcState) :
    chainVis R₀ ov₀ [R₁, R₂] = visAdapter R₁ (visAdapter R₀ ov₀ R₁) R₂ := rfl

/-- **At an assembled record the one-depth chain is the reviewed hand-off**: its terminal record is the handed
state, and its terminal oracles are the hand-off's adapters. -/
theorem chainRecord_handoff (D : List Cell) (P : TargetPayload) (hok : targetAvailable R₀ D P = true) :
    chainRecord R₀ [(handoff R₀ D P hok o₀ ov₀).state] = (handoff R₀ D P hok o₀ ov₀).state := rfl

theorem chainRotor_handoff (D : List Cell) (P : TargetPayload) (hok : targetAvailable R₀ D P = true) :
    chainRotor R₀ o₀ [(handoff R₀ D P hok o₀ ov₀).state] = (handoff R₀ D P hok o₀ ov₀).rotor := rfl

theorem chainVis_handoff (D : List Cell) (P : TargetPayload) (hok : targetAvailable R₀ D P = true) :
    chainVis R₀ ov₀ [(handoff R₀ D P hok o₀ ov₀).state] = (handoff R₀ D P hok o₀ ov₀).vis := rfl

/-- Chains concatenate: the terminal record of `c₁ ++ c₂` is that of `c₂` started at the terminal record of
`c₁`. -/
theorem chainRecord_append (c₁ c₂ : List StoredArcState) :
    chainRecord R₀ (c₁ ++ c₂) = chainRecord (chainRecord R₀ c₁) c₂ := by
  induction c₁ generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih => exact ih R₁

theorem chainRecord_snoc (c : List StoredArcState) (R' : StoredArcState) : chainRecord R₀ (c ++ [R']) = R' := by
  rw [chainRecord_append]
  rfl

/-- The terminal record is one of the records of the chain. -/
theorem chainRecord_mem (Rs : List StoredArcState) : chainRecord R₀ Rs ∈ R₀ :: Rs := by
  induction Rs generalizing R₀ with
  | nil => exact List.mem_cons_self
  | cons R₁ rest ih => exact List.mem_cons_of_mem _ (ih R₁)

/-- **Chains concatenate**, pointwise: the terminal rotor oracle of `c₁ ++ c₂` is the terminal oracle of `c₂`
started at the terminal record and oracle of `c₁` (the two typings of the terminal domain are propositionally
equal, so the statement is pointwise). -/
theorem chainRotor_append_apply (c₁ c₂ : List StoredArcState) (x : Cell)
    (h₁ : ¬ (chainRecord R₀ (c₁ ++ c₂)).Material x) (h₂ : ¬ (chainRecord (chainRecord R₀ c₁) c₂).Material x) :
    chainRotor R₀ o₀ (c₁ ++ c₂) ⟨x, h₁⟩ = chainRotor (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) c₂ ⟨x, h₂⟩ := by
  induction c₁ generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih => exact ih R₁ (rotorAdapter R₀ o₀ R₁) h₁ h₂

theorem chainVis_append_apply (c₁ c₂ : List StoredArcState) (u : Cell)
    (h₁ : ¬ (chainRecord R₀ (c₁ ++ c₂)).erase.NDom u) (h₂ : ¬ (chainRecord (chainRecord R₀ c₁) c₂).erase.NDom u) :
    chainVis R₀ ov₀ (c₁ ++ c₂) ⟨u, h₁⟩ = chainVis (chainRecord R₀ c₁) (chainVis R₀ ov₀ c₁) c₂ ⟨u, h₂⟩ := by
  induction c₁ generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih => exact ih R₁ (visAdapter R₀ ov₀ R₁) h₁ h₂

/-- **Successive levels**: the terminal rotor oracle of a chain extended by one record is the reviewed
`rotorAdapter` of the previous terminal oracle (pointwise). -/
theorem chainRotor_snoc_apply (c : List StoredArcState) (R' : StoredArcState) (x : Cell)
    (h₁ : ¬ (chainRecord R₀ (c ++ [R'])).Material x) (h₂ : ¬ R'.Material x) :
    chainRotor R₀ o₀ (c ++ [R']) ⟨x, h₁⟩ = rotorAdapter (chainRecord R₀ c) (chainRotor R₀ o₀ c) R' ⟨x, h₂⟩ :=
  chainRotor_append_apply R₀ o₀ c [R'] x h₁ h₂

theorem chainVis_snoc_apply (c : List StoredArcState) (R' : StoredArcState) (u : Cell)
    (h₁ : ¬ (chainRecord R₀ (c ++ [R'])).erase.NDom u) (h₂ : ¬ R'.erase.NDom u) :
    chainVis R₀ ov₀ (c ++ [R']) ⟨u, h₁⟩ = visAdapter (chainRecord R₀ c) (chainVis R₀ ov₀ c) R' ⟨u, h₂⟩ :=
  chainVis_append_apply R₀ ov₀ c [R'] u h₁ h₂

/-- **Separately justified evaluation of the nested closures**: at a cell outside the material of every record
of the chain, the terminal rotor oracle returns the original oracle's answer. A characterisation of the nested
definition at such cells, not a replacement of it. -/
theorem chainRotor_apply_external (Rs : List StoredArcState) (x : Cell) (hx : ∀ R ∈ R₀ :: Rs, ¬ R.Material x)
    (h : ¬ (chainRecord R₀ Rs).Material x) :
    chainRotor R₀ o₀ Rs ⟨x, h⟩ = o₀ ⟨x, hx R₀ List.mem_cons_self⟩ := by
  induction Rs generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih =>
    have hx' : ∀ R ∈ R₁ :: rest, ¬ R.Material x := fun R hR => hx R (List.mem_cons_of_mem _ hR)
    exact (ih R₁ (rotorAdapter R₀ o₀ R₁) hx' h).trans
      (rotorAdapter_external R₀ o₀ R₁ ⟨x, hx' R₁ List.mem_cons_self⟩ (hx R₀ List.mem_cons_self))

/-- The visitedness counterpart: off the forced cells and outside dom(N) of every record, the terminal
visitedness oracle returns the original oracle's answer. -/
theorem chainVis_apply_external (Rs : List StoredArcState) (u : Cell)
    (hu : ∀ R ∈ R₀ :: Rs, ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u) (h : ¬ (chainRecord R₀ Rs).erase.NDom u) :
    chainVis R₀ ov₀ Rs ⟨u, h⟩ = ov₀ ⟨u, (hu R₀ List.mem_cons_self).1⟩ := by
  induction Rs generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih =>
    have hu' : ∀ R ∈ R₁ :: rest, ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u :=
      fun R hR => hu R (List.mem_cons_of_mem _ hR)
    exact (ih R₁ (visAdapter R₀ ov₀ R₁) hu' h).trans
      (visAdapter_external R₀ ov₀ R₁ ⟨u, (hu' R₁ List.mem_cons_self).1⟩ (hu R₀ List.mem_cons_self).2
        (hu R₀ List.mem_cons_self).1)

/-- **Equal footprints never force equal retained closures**: two original rotor oracles that differ at a cell
outside the material of every record of the chain give different terminal rotor oracles. -/
theorem chainRotor_ne_of_ne (o₂ : {c : Cell // ¬ R₀.Material c} → Rotor) (Rs : List StoredArcState) (x : Cell)
    (hx : ∀ R ∈ R₀ :: Rs, ¬ R.Material x)
    (hne : o₂ ⟨x, hx R₀ List.mem_cons_self⟩ ≠ o₀ ⟨x, hx R₀ List.mem_cons_self⟩) :
    chainRotor R₀ o₂ Rs ≠ chainRotor R₀ o₀ Rs := by
  intro heq
  apply hne
  have hterm : ¬ (chainRecord R₀ Rs).Material x := hx _ (chainRecord_mem R₀ Rs)
  have e := congrFun heq ⟨x, hterm⟩
  rw [chainRotor_apply_external R₀ o₂ Rs x hx hterm, chainRotor_apply_external R₀ o₀ Rs x hx hterm] at e
  exact e

/-! ### The records at every level -/

theorem chainLevel_zero (Rs : List StoredArcState) : chainLevel R₀ Rs 0 = R₀ := rfl

theorem chainLevel_length (Rs : List StoredArcState) : chainLevel R₀ Rs Rs.length = chainRecord R₀ Rs := by
  unfold chainLevel
  rw [List.take_length]

theorem chainLevel_succ_cons (R₁ : StoredArcState) (rest : List StoredArcState) (j : Nat) :
    chainLevel R₀ (R₁ :: rest) (j + 1) = chainLevel R₁ rest j := rfl

/-- **Every intermediate record is explicit**: the record at level j + 1 is the j-th listed record. -/
theorem chainLevel_succ (Rs : List StoredArcState) (j : Nat) (hj : j < Rs.length) :
    chainLevel R₀ Rs (j + 1) = Rs[j] := by
  induction Rs generalizing R₀ j with
  | nil => exact absurd hj (Nat.not_lt_zero j)
  | cons R₁ rest ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      rw [chainLevel_succ_cons, List.getElem_cons_succ]
      exact ih R₁ j' (by rw [List.length_cons] at hj; omega)

end ChainFacts

/-! ## Ordered translation of a terminal transcript to the original oracles -/

/-- The translation of a transcript lawful at the terminal record, with its lawfulness at the root: the
identity at depth zero; otherwise FIRST the translation through the chain from the next record (rooted at the
current level's adapters), THEN one reviewed level `underlyingList` from that record down to the current one. -/
noncomputable def chainTranslate : (R₀ : StoredArcState) → (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) →
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) → (Rs : List StoredArcState) → (ts : List Query) →
    (∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs)) → {us : List Query // ∀ q ∈ us, q.Lawful R₀}
  | _, _, _, [], ts, h => ⟨ts, h⟩
  | R₀, o₀, ov₀, R₁ :: rest, ts, h =>
    ⟨underlyingList R₀ o₀ ov₀ R₁ (chainTranslate R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest ts h).1
        (chainTranslate R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest ts h).2,
      underlyingList_lawful R₀ o₀ ov₀ R₁ _ _⟩

/-- **The ordered translation of a terminal transcript** to the questions sent to the original oracles, level by
level downward (the link nearest the terminal first, the link to the root last). -/
noncomputable def chainUnderlying (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (ts : List Query)
    (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs)) : List Query :=
  (chainTranslate R₀ o₀ ov₀ Rs ts h).1

/-- The translation of a terminal event list, with its lawfulness at the root: as `chainTranslate`, through the
reviewed single-level `underlyingEvents`. -/
noncomputable def chainTranslateEvents : (R₀ : StoredArcState) → (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) →
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) → (Rs : List StoredArcState) → (evs : List Event) →
    (∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs)) → {us : List Event // ∀ ev ∈ us, ev.Lawful R₀}
  | _, _, _, [], evs, h => ⟨evs, h⟩
  | R₀, o₀, ov₀, R₁ :: rest, evs, h =>
    ⟨underlyingEvents R₀ o₀ ov₀ R₁ (chainTranslateEvents R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest evs h).1
        (chainTranslateEvents R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest evs h).2,
      underlyingEvents_lawful R₀ o₀ ov₀ R₁ _ _⟩

/-- **The ordered translation of a terminal event list**: every question replaced, level by level downward, by
the questions it causes at the original oracles; every parity-input event kept, with its value, in position. -/
noncomputable def chainUnderlyingEvents (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs)) : List Event :=
  (chainTranslateEvents R₀ o₀ ov₀ Rs evs h).1

/-- The translation of a footprint segmented by the caller (stages, phases): segment by segment, the boundaries
kept. -/
noncomputable def chainUnderlyingSegments (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) :
    (segs : List (List Event)) → (∀ seg ∈ segs, ∀ ev ∈ seg, ev.Lawful (chainRecord R₀ Rs)) → List (List Event)
  | [], _ => []
  | seg :: segs, h =>
    chainUnderlyingEvents R₀ o₀ ov₀ Rs seg (h seg List.mem_cons_self) ::
      chainUnderlyingSegments R₀ o₀ ov₀ Rs segs (fun s hs => h s (List.mem_cons_of_mem _ hs))

/-! ## General facts on the reviewed single-level translation used below -/

section SingleLevel
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-- **Provenance from the adapter operations**: every question the adapters ask for one logical query carries
the lower oracle's own answer. -/
theorem underlyingOf_agrees_self (q : Query) (h : q.Lawful R') :
    ∀ q' ∈ underlyingOf R o ov R' q h, q'.AgreesWith R o ov := by
  cases q with
  | rotor x r =>
    intro q' hq'
    have hq'' : q' ∈ (rotorAdapterQ R o R' ⟨x, h⟩).2 := hq'
    rw [rotorAdapterQ_snd] at hq''
    exact lookupTile2Q_agrees_self R o ov _ q' hq''
  | vis u b =>
    intro q' hq'
    have hq'' : q' ∈ (visited2Q R ov u).2 := hq'
    exact visited2Q_agrees_self R o ov u q' hq''

theorem underlyingList_agrees_self (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') :
    ∀ q' ∈ underlyingList R o ov R' ts h, q'.AgreesWith R o ov := by
  induction ts with
  | nil => intro q' hq'; cases hq'
  | cons q ts ih =>
    intro q' hq'
    rw [underlyingList_cons, List.mem_append] at hq'
    rcases hq' with hq' | hq'
    · exact underlyingOf_agrees_self R o ov R' q _ q' hq'
    · exact ih _ q' hq'

theorem underlyingEvents_agrees_self (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') :
    ∀ q', Event.query q' ∈ underlyingEvents R o ov R' evs h → q'.AgreesWith R o ov := by
  intro q' hq'
  obtain ⟨q, hq, hmem⟩ := underlyingEvents_query_origin R o ov R' evs h q' hq'
  exact underlyingOf_agrees_self R o ov R' q _ q' hmem

/-- The origin of a translated question: one logical query of the transcript, whose adapter call asked it. -/
theorem underlyingList_origin (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') (q' : Query)
    (hq' : q' ∈ underlyingList R o ov R' ts h) : ∃ q, ∃ hq : q ∈ ts, q' ∈ underlyingOf R o ov R' q (h q hq) := by
  induction ts with
  | nil => cases hq'
  | cons p ts ih =>
    rw [underlyingList_cons, List.mem_append] at hq'
    rcases hq' with hq' | hq'
    · exact ⟨p, List.mem_cons_self, hq'⟩
    · obtain ⟨q, hq, hmem⟩ := ih _ hq'
      exact ⟨q, List.mem_cons_of_mem _ hq, hmem⟩

/-- **The shape of a translated rotor question**: the same cell, outside the lower material, with the lower
oracle's answer. -/
theorem underlyingOf_rotor_mem (x : Cell) (r : Rotor) (h : ¬ R'.Material x) (q' : Query)
    (hq' : q' ∈ underlyingOf R o ov R' (.rotor x r) h) : ∃ hm : ¬ R.Material x, q' = .rotor x (o ⟨x, hm⟩) := by
  by_cases hm : R.Material x
  · rw [underlyingOf_rotor_old R o ov R' x r h hm] at hq'
    cases hq'
  · rw [underlyingOf_rotor_external R o ov R' x r h hm, List.mem_singleton] at hq'
    exact ⟨hm, hq'⟩

/-- **The shape of a translated visitedness question**: the same cell, outside the lower dom(N) and off the lower
forced cells, with the lower oracle's answer. -/
theorem underlyingOf_vis_mem (u : Cell) (b : Bool) (h : ¬ R'.erase.NDom u) (q' : Query)
    (hq' : q' ∈ underlyingOf R o ov R' (.vis u b) h) :
    ∃ hn : ¬ R.erase.NDom u, ¬ ForcedVisited R u ∧ q' = .vis u (ov ⟨u, hn⟩) := by
  by_cases hs : ForcedVisited R u ∨ R.erase.NDom u
  · rw [underlyingOf_vis_old R o ov R' u b h hs] at hq'
    cases hq'
  · have hf : ¬ ForcedVisited R u := fun hf => hs (Or.inl hf)
    have hn : ¬ R.erase.NDom u := fun hn => hs (Or.inr hn)
    rw [underlyingOf_vis_external R o ov R' u b h hf hn, List.mem_singleton] at hq'
    exact ⟨hn, hf, hq'⟩

/-- A translation of a transcript whose every query is answered by the lower record is empty. -/
theorem underlyingList_eq_nil_of (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R')
    (hnil : ∀ q (hq : q ∈ ts), underlyingOf R o ov R' q (h q hq) = []) : underlyingList R o ov R' ts h = [] := by
  induction ts with
  | nil => rfl
  | cons q ts ih =>
    rw [underlyingList_cons, hnil q List.mem_cons_self, List.nil_append]
    exact ih _ (fun q' hq' => hnil q' (List.mem_cons_of_mem _ hq'))

end SingleLevel

/-! ## Laws of the ordered translation -/

section Laws
variable (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
  (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)

/-- **Lawful access at the root**: every translated question is lawful for the ORIGINAL record. -/
theorem chainUnderlying_lawful (Rs : List StoredArcState) (ts : List Query) (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs)) :
    ∀ q ∈ chainUnderlying R₀ o₀ ov₀ Rs ts h, q.Lawful R₀ :=
  (chainTranslate R₀ o₀ ov₀ Rs ts h).2

/-- **Identity law**: at depth zero the translation is the transcript itself. -/
theorem chainUnderlying_nil (ts : List Query) (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ [])) :
    chainUnderlying R₀ o₀ ov₀ [] ts h = ts := rfl

/-- **The order, one step**: through the chain from the next record first, then the reviewed link from that record
down to the root last. -/
theorem chainUnderlying_link (R₁ : StoredArcState) (rest : List StoredArcState) (ts : List Query)
    (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ (R₁ :: rest))) :
    chainUnderlying R₀ o₀ ov₀ (R₁ :: rest) ts h =
      underlyingList R₀ o₀ ov₀ R₁ (chainUnderlying R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest ts h)
        (chainUnderlying_lawful R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest ts h) := rfl

/-- **One-link reduction**: a chain of depth one translates by the reviewed single-level translation. -/
theorem chainUnderlying_single (R₁ : StoredArcState) (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R₁) :
    chainUnderlying R₀ o₀ ov₀ [R₁] ts h = underlyingList R₀ o₀ ov₀ R₁ ts h := rfl

/-- **Two links**: first the link R₂ → R₁ (the level-1 adapters), then R₁ → R₀ (the original oracles). -/
theorem chainUnderlying_pair (R₁ R₂ : StoredArcState) (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R₂) :
    chainUnderlying R₀ o₀ ov₀ [R₁, R₂] ts h =
      underlyingList R₀ o₀ ov₀ R₁ (underlyingList R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) R₂ ts h)
        (underlyingList_lawful R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) R₂ ts h) := rfl

theorem chainUnderlying_congr (Rs : List StoredArcState) (ts ts' : List Query) (e : ts = ts')
    (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs)) (h' : ∀ q ∈ ts', q.Lawful (chainRecord R₀ Rs)) :
    chainUnderlying R₀ o₀ ov₀ Rs ts h = chainUnderlying R₀ o₀ ov₀ Rs ts' h' := by
  subst e
  rfl

/-- **Chain concatenation, with the order explicit**: the translation through `c₁ ++ c₂` translates through the
upper chain `c₂` (started at the terminal record and oracles of `c₁`) FIRST, then through the lower chain `c₁`. -/
theorem chainUnderlying_chain_append (c₁ c₂ : List StoredArcState) (ts : List Query)
    (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ (c₁ ++ c₂)))
    (h' : ∀ q ∈ ts, q.Lawful (chainRecord (chainRecord R₀ c₁) c₂)) :
    chainUnderlying R₀ o₀ ov₀ (c₁ ++ c₂) ts h =
      chainUnderlying R₀ o₀ ov₀ c₁
        (chainUnderlying (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) c₂ ts h')
        (chainUnderlying_lawful (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) c₂ ts h') := by
  induction c₁ generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih =>
    exact underlyingList_congr R₀ o₀ ov₀ R₁ _ _ (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h h') _ _

/-- The translation of the empty transcript is empty, at every depth. -/
theorem chainUnderlying_transcript_nil (Rs : List StoredArcState) (h : ∀ q ∈ ([] : List Query), q.Lawful (chainRecord R₀ Rs)) :
    chainUnderlying R₀ o₀ ov₀ Rs [] h = [] := by
  induction Rs generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih =>
    exact underlyingList_of_eq_nil R₀ o₀ ov₀ R₁ _ (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h) _

/-- **Distribution over ordered concatenation**: the translation of `l₁ ++ l₂` is the translation of `l₁`, then
that of `l₂`. -/
theorem chainUnderlying_append (Rs : List StoredArcState) (l₁ l₂ : List Query)
    (h : ∀ q ∈ l₁ ++ l₂, q.Lawful (chainRecord R₀ Rs)) (h₁ : ∀ q ∈ l₁, q.Lawful (chainRecord R₀ Rs))
    (h₂ : ∀ q ∈ l₂, q.Lawful (chainRecord R₀ Rs)) :
    chainUnderlying R₀ o₀ ov₀ Rs (l₁ ++ l₂) h = chainUnderlying R₀ o₀ ov₀ Rs l₁ h₁ ++ chainUnderlying R₀ o₀ ov₀ Rs l₂ h₂ := by
  induction Rs generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih =>
    exact underlyingList_of_eq_append R₀ o₀ ov₀ R₁ _ _ _ (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h h₁ h₂) _
      (chainUnderlying_lawful R₁ _ _ rest l₁ h₁) (chainUnderlying_lawful R₁ _ _ rest l₂ h₂)

/-- **Order and multiplicity**: the translation of `q :: ts` is the translation of `q`, then that of `ts`. -/
theorem chainUnderlying_cons (Rs : List StoredArcState) (q : Query) (ts : List Query)
    (h : ∀ q' ∈ q :: ts, q'.Lawful (chainRecord R₀ Rs)) :
    chainUnderlying R₀ o₀ ov₀ Rs (q :: ts) h =
      chainUnderlying R₀ o₀ ov₀ Rs [q] (fun q' hq' => h q' (by rw [List.mem_singleton] at hq'; rw [hq']; exact List.mem_cons_self)) ++
        chainUnderlying R₀ o₀ ov₀ Rs ts (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) :=
  chainUnderlying_append R₀ o₀ ov₀ Rs [q] ts h _ _

/-- **Repeated queries are translated each time**: no memoisation, uniqueness or savings is claimed. -/
theorem chainUnderlying_repeat (Rs : List StoredArcState) (q : Query) (h : ∀ q' ∈ [q, q], q'.Lawful (chainRecord R₀ Rs))
    (h₁ : ∀ q' ∈ [q], q'.Lawful (chainRecord R₀ Rs)) :
    chainUnderlying R₀ o₀ ov₀ Rs [q, q] h = chainUnderlying R₀ o₀ ov₀ Rs [q] h₁ ++ chainUnderlying R₀ o₀ ov₀ Rs [q] h₁ :=
  chainUnderlying_append R₀ o₀ ov₀ Rs [q] [q] h h₁ h₁

/-- **The translation does not increase the length** (events are counted, including repeated questions). -/
theorem chainUnderlying_length_le (Rs : List StoredArcState) (ts : List Query) (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs)) :
    (chainUnderlying R₀ o₀ ov₀ Rs ts h).length ≤ ts.length := by
  induction Rs generalizing R₀ with
  | nil => exact Nat.le_refl _
  | cons R₁ rest ih =>
    exact Nat.le_trans (underlyingList_length R₀ o₀ ov₀ R₁ _ _) (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h)

/-- **Answer provenance at the root, from the adapter operations**: in a chain of positive depth every
translated question carries the original oracle's own answer. -/
theorem chainUnderlying_agrees_root (R₁ : StoredArcState) (rest : List StoredArcState) (ts : List Query)
    (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ (R₁ :: rest))) :
    ∀ q ∈ chainUnderlying R₀ o₀ ov₀ (R₁ :: rest) ts h, q.AgreesWith R₀ o₀ ov₀ :=
  underlyingList_agrees_self R₀ o₀ ov₀ R₁ _ _

/-- At any depth, provided the terminal transcript records the terminal oracles' own answers. -/
theorem chainUnderlying_agrees_self (Rs : List StoredArcState) (ts : List Query)
    (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs))
    (hprov : ∀ q ∈ ts, q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs)) :
    ∀ q ∈ chainUnderlying R₀ o₀ ov₀ Rs ts h, q.AgreesWith R₀ o₀ ov₀ := by
  cases Rs with
  | nil => exact hprov
  | cons R₁ rest => exact chainUnderlying_agrees_root R₀ o₀ ov₀ R₁ rest ts h

/-- **Every intermediate level**: for any split of a chain whose upper part is non-empty, the translation factors
through the intermediate transcript at the split record, which is lawful there and carries that level's own
oracle answers. -/
theorem chainUnderlying_factor (c₁ : List StoredArcState) (R' : StoredArcState) (c₂ : List StoredArcState)
    (ts : List Query) (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ (c₁ ++ R' :: c₂)))
    (h' : ∀ q ∈ ts, q.Lawful (chainRecord (chainRecord R₀ c₁) (R' :: c₂))) :
    chainUnderlying R₀ o₀ ov₀ (c₁ ++ R' :: c₂) ts h =
        chainUnderlying R₀ o₀ ov₀ c₁
          (chainUnderlying (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) (R' :: c₂) ts h')
          (chainUnderlying_lawful _ _ _ (R' :: c₂) ts h') ∧
      ∀ q ∈ chainUnderlying (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) (R' :: c₂) ts h',
        q.Lawful (chainRecord R₀ c₁) ∧ q.AgreesWith (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) :=
  ⟨chainUnderlying_chain_append R₀ o₀ ov₀ c₁ (R' :: c₂) ts h h',
    fun q hq => ⟨chainUnderlying_lawful _ _ _ _ ts h' q hq, chainUnderlying_agrees_root _ _ _ R' c₂ ts h' q hq⟩⟩

/-- **Every root question passes through every level it traversed**: it comes from one terminal question of the
same kind at the same cell, and the cell lies outside the domain of every level — outside the material of every
record for a rotor question; outside dom(N) and off the forced cells of every non-terminal record, and outside
the terminal dom(N), for a visitedness question. Structural: no answer is involved. -/
theorem chainUnderlying_passes (Rs : List StoredArcState) (ts : List Query) (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs)) :
    ∀ q' ∈ chainUnderlying R₀ o₀ ov₀ Rs ts h, ∃ q ∈ ts,
      (∃ x r r', q = .rotor x r ∧ q' = .rotor x r' ∧ ∀ j ≤ Rs.length, ¬ (chainLevel R₀ Rs j).Material x) ∨
      (∃ u b b', q = .vis u b ∧ q' = .vis u b' ∧
        (∀ j < Rs.length, ¬ (chainLevel R₀ Rs j).erase.NDom u ∧ ¬ ForcedVisited (chainLevel R₀ Rs j) u) ∧
        ¬ (chainRecord R₀ Rs).erase.NDom u) := by
  induction Rs generalizing R₀ with
  | nil =>
    intro q' hq'
    refine ⟨q', hq', ?_⟩
    have hl := h q' hq'
    cases q' with
    | rotor x r =>
      refine Or.inl ⟨x, r, r, rfl, rfl, ?_⟩
      intro j hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      exact hl
    | vis u b =>
      exact Or.inr ⟨u, b, b, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), hl⟩
  | cons R₁ rest ih =>
    intro q' hq'
    obtain ⟨q₁, hq₁, hmem⟩ := underlyingList_origin R₀ o₀ ov₀ R₁
      (chainUnderlying R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest ts h)
      (chainUnderlying_lawful R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest ts h) q' hq'
    obtain ⟨q, hq, hshape⟩ := ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h q₁ hq₁
    refine ⟨q, hq, ?_⟩
    rcases hshape with ⟨x, r, r₁, rfl, rfl, hx⟩ | ⟨u, b, b₁, rfl, rfl, hu, hterm⟩
    · obtain ⟨hm, rfl⟩ := underlyingOf_rotor_mem R₀ o₀ ov₀ R₁ x r₁ _ q' hmem
      refine Or.inl ⟨x, r, o₀ ⟨x, hm⟩, rfl, rfl, ?_⟩
      intro j hj
      cases j with
      | zero => exact hm
      | succ j' => exact hx j' (by rw [List.length_cons] at hj; omega)
    · obtain ⟨hn, hf, rfl⟩ := underlyingOf_vis_mem R₀ o₀ ov₀ R₁ u b₁ _ q' hmem
      refine Or.inr ⟨u, b, ov₀ ⟨u, hn⟩, rfl, rfl, ?_, hterm⟩
      intro j hj
      cases j with
      | zero => exact ⟨hn, hf⟩
      | succ j' => exact hu j' (by rw [List.length_cons] at hj; omega)

/-- **Answered internally, no original-oracle question**: a terminal rotor query whose cell lies in the material
of a non-terminal level is answered there by the stored reconciled rotor, and its translation is empty. -/
theorem chainUnderlying_rotor_internal (Rs : List StoredArcState) (x : Cell) (r : Rotor)
    (h : ∀ q ∈ [Query.rotor x r], q.Lawful (chainRecord R₀ Rs))
    (hint : ∃ j < Rs.length, (chainLevel R₀ Rs j).Material x) :
    chainUnderlying R₀ o₀ ov₀ Rs [.rotor x r] h = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q' hq'
  obtain ⟨j, hj, hm⟩ := hint
  obtain ⟨q, hq, hshape⟩ := chainUnderlying_passes R₀ o₀ ov₀ Rs _ h q' hq'
  rw [List.mem_singleton] at hq
  subst hq
  rcases hshape with ⟨x', r₀, r', he, _, hx⟩ | ⟨_, _, _, he, _, _, _⟩
  · cases he
    exact hx j (Nat.le_of_lt hj) hm
  · cases he

/-- A terminal visitedness query whose cell is forced or stored at a non-terminal level is answered there; its
translation is empty. -/
theorem chainUnderlying_vis_internal (Rs : List StoredArcState) (u : Cell) (b : Bool)
    (h : ∀ q ∈ [Query.vis u b], q.Lawful (chainRecord R₀ Rs))
    (hint : ∃ j < Rs.length, ForcedVisited (chainLevel R₀ Rs j) u ∨ (chainLevel R₀ Rs j).erase.NDom u) :
    chainUnderlying R₀ o₀ ov₀ Rs [.vis u b] h = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q' hq'
  obtain ⟨j, hj, hs⟩ := hint
  obtain ⟨q, hq, hshape⟩ := chainUnderlying_passes R₀ o₀ ov₀ Rs _ h q' hq'
  rw [List.mem_singleton] at hq
  subst hq
  rcases hshape with ⟨_, _, _, he, _, _⟩ | ⟨u', b₀, b', he, _, hu, _⟩
  · cases he
  · cases he
    rcases hs with hs | hs
    · exact (hu j hj).2 hs
    · exact (hu j hj).1 hs

/-- **Internal answers, at any level**: if a terminal query's translation through the upper part of a chain (from
level `c₁.length` upward) is already empty, its translation through the whole chain is empty. -/
theorem chainUnderlying_internal (c₁ c₂ : List StoredArcState) (q : Query)
    (h : ∀ q' ∈ [q], q'.Lawful (chainRecord R₀ (c₁ ++ c₂)))
    (h' : ∀ q' ∈ [q], q'.Lawful (chainRecord (chainRecord R₀ c₁) c₂))
    (hint : chainUnderlying (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) c₂ [q] h' = []) :
    chainUnderlying R₀ o₀ ov₀ (c₁ ++ c₂) [q] h = [] := by
  exact (chainUnderlying_chain_append R₀ o₀ ov₀ c₁ c₂ [q] h h').trans
    ((chainUnderlying_congr R₀ o₀ ov₀ c₁ _ [] hint _ (fun q' hq' => by cases hq')).trans
      (chainUnderlying_transcript_nil R₀ o₀ ov₀ c₁ _))

/-! ### Event lists -/

theorem chainUnderlyingEvents_lawful (Rs : List StoredArcState) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs)) : ∀ ev ∈ chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h, ev.Lawful R₀ :=
  (chainTranslateEvents R₀ o₀ ov₀ Rs evs h).2

theorem chainUnderlyingEvents_nil (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ [])) :
    chainUnderlyingEvents R₀ o₀ ov₀ [] evs h = evs := rfl

theorem chainUnderlyingEvents_link (R₁ : StoredArcState) (rest : List StoredArcState) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ (R₁ :: rest))) :
    chainUnderlyingEvents R₀ o₀ ov₀ (R₁ :: rest) evs h =
      underlyingEvents R₀ o₀ ov₀ R₁ (chainUnderlyingEvents R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest evs h)
        (chainUnderlyingEvents_lawful R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest evs h) := rfl

/-- **One-link reduction** for event lists: the reviewed `underlyingEvents`. -/
theorem chainUnderlyingEvents_single (R₁ : StoredArcState) (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R₁) :
    chainUnderlyingEvents R₀ o₀ ov₀ [R₁] evs h = underlyingEvents R₀ o₀ ov₀ R₁ evs h := rfl

theorem chainUnderlyingEvents_pair (R₁ R₂ : StoredArcState) (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R₂) :
    chainUnderlyingEvents R₀ o₀ ov₀ [R₁, R₂] evs h =
      underlyingEvents R₀ o₀ ov₀ R₁ (underlyingEvents R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) R₂ evs h)
        (underlyingEvents_lawful R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) R₂ evs h) := rfl

theorem chainUnderlyingEvents_congr (Rs : List StoredArcState) (evs evs' : List Event) (e : evs = evs')
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs)) (h' : ∀ ev ∈ evs', ev.Lawful (chainRecord R₀ Rs)) :
    chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h = chainUnderlyingEvents R₀ o₀ ov₀ Rs evs' h' := by
  subst e
  rfl

theorem chainUnderlyingEvents_chain_append (c₁ c₂ : List StoredArcState) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ (c₁ ++ c₂)))
    (h' : ∀ ev ∈ evs, ev.Lawful (chainRecord (chainRecord R₀ c₁) c₂)) :
    chainUnderlyingEvents R₀ o₀ ov₀ (c₁ ++ c₂) evs h =
      chainUnderlyingEvents R₀ o₀ ov₀ c₁
        (chainUnderlyingEvents (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) c₂ evs h')
        (chainUnderlyingEvents_lawful (chainRecord R₀ c₁) (chainRotor R₀ o₀ c₁) (chainVis R₀ ov₀ c₁) c₂ evs h') := by
  induction c₁ generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih =>
    exact underlyingEvents_congr R₀ o₀ ov₀ R₁ _ _ (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h h') _ _

/-- **Distribution over ordered concatenation** of event lists. -/
theorem chainUnderlyingEvents_append (Rs : List StoredArcState) (l₁ l₂ : List Event)
    (h : ∀ ev ∈ l₁ ++ l₂, ev.Lawful (chainRecord R₀ Rs)) (h₁ : ∀ ev ∈ l₁, ev.Lawful (chainRecord R₀ Rs))
    (h₂ : ∀ ev ∈ l₂, ev.Lawful (chainRecord R₀ Rs)) :
    chainUnderlyingEvents R₀ o₀ ov₀ Rs (l₁ ++ l₂) h =
      chainUnderlyingEvents R₀ o₀ ov₀ Rs l₁ h₁ ++ chainUnderlyingEvents R₀ o₀ ov₀ Rs l₂ h₂ := by
  induction Rs generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih =>
    exact underlyingEvents_of_eq_append R₀ o₀ ov₀ R₁ _ _ _ (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h h₁ h₂) _
      (chainUnderlyingEvents_lawful R₁ _ _ rest l₁ h₁) (chainUnderlyingEvents_lawful R₁ _ _ rest l₂ h₂)

/-- The event-list translation does not increase the length. -/
theorem chainUnderlyingEvents_length_le (Rs : List StoredArcState) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs)) : (chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h).length ≤ evs.length := by
  induction Rs generalizing R₀ with
  | nil => exact Nat.le_refl _
  | cons R₁ rest ih =>
    exact Nat.le_trans (underlyingEvents_length_le R₀ o₀ ov₀ R₁ _ _) (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h)

/-- **Input events are preserved exactly**: the parity-input sequence of the translation — values and relative
positions — is that of the terminal event list (preparation zeros and decoded coordinates alike: no oracle
answers them). -/
theorem chainUnderlyingEvents_inputs (Rs : List StoredArcState) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs)) :
    eventInputs (chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h) = eventInputs evs := by
  induction Rs generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih =>
    exact (underlyingEvents_inputs R₀ o₀ ov₀ R₁ _ _).trans (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h)

theorem mem_chainUnderlyingEvents_input (Rs : List StoredArcState) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs)) (req : ParityRequest) (v : Parity) :
    Event.input req v ∈ chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h ↔ Event.input req v ∈ evs := by
  induction Rs generalizing R₀ with
  | nil => exact Iff.rfl
  | cons R₁ rest ih =>
    exact (mem_underlyingEvents_input R₀ o₀ ov₀ R₁ _ _ req v).trans (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h)

/-- The translation of a question list, as events, is the translated list, as events. -/
theorem chainUnderlyingEvents_queries (Rs : List StoredArcState) (qs : List Query)
    (h : ∀ ev ∈ qs.map Event.query, ev.Lawful (chainRecord R₀ Rs)) (hq : ∀ q ∈ qs, q.Lawful (chainRecord R₀ Rs)) :
    chainUnderlyingEvents R₀ o₀ ov₀ Rs (qs.map Event.query) h = (chainUnderlying R₀ o₀ ov₀ Rs qs hq).map Event.query := by
  induction Rs generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih =>
    exact (underlyingEvents_congr R₀ o₀ ov₀ R₁ _ _ (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h hq) _
      (fun ev hev => by
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hev
        exact chainUnderlying_lawful R₁ _ _ rest qs hq q hq')).trans
      (underlyingEvents_queries R₀ o₀ ov₀ R₁ _ _ (chainUnderlying_lawful R₁ _ _ rest qs hq))

/-- **The questions of a translated event list are the ordered translation of its logical questions.** -/
theorem eventQueries_chainUnderlyingEvents (Rs : List StoredArcState) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs)) :
    eventQueries (chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h) =
      chainUnderlying R₀ o₀ ov₀ Rs (eventQueries evs) (eventQueries_lawful _ evs h) := by
  induction Rs generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih =>
    exact (eventQueries_underlyingEvents R₀ o₀ ov₀ R₁ _ _).trans
      (underlyingList_congr R₀ o₀ ov₀ R₁ _ _ (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h) _ _)

/-- **Questions retained before a failure stay, in order**: the translation of a prefix is a prefix of the
translation. -/
theorem chainUnderlyingEvents_prefix (Rs : List StoredArcState) (l₁ l₂ : List Event) (hp : l₁ <+: l₂)
    (h₁ : ∀ ev ∈ l₁, ev.Lawful (chainRecord R₀ Rs)) (h₂ : ∀ ev ∈ l₂, ev.Lawful (chainRecord R₀ Rs)) :
    chainUnderlyingEvents R₀ o₀ ov₀ Rs l₁ h₁ <+: chainUnderlyingEvents R₀ o₀ ov₀ Rs l₂ h₂ := by
  obtain ⟨t, rfl⟩ := hp
  rw [chainUnderlyingEvents_append R₀ o₀ ov₀ Rs l₁ t h₂ h₁ (fun ev hev => h₂ ev (List.mem_append.mpr (Or.inr hev)))]
  exact List.prefix_append _ _

/-- The translation of the empty event list is empty, at every depth. -/
theorem chainUnderlyingEvents_empty (Rs : List StoredArcState) (h : ∀ ev ∈ ([] : List Event), ev.Lawful (chainRecord R₀ Rs)) :
    chainUnderlyingEvents R₀ o₀ ov₀ Rs [] h = [] := by
  induction Rs generalizing R₀ with
  | nil => rfl
  | cons R₁ rest ih =>
    exact underlyingEvents_congr R₀ o₀ ov₀ R₁ _ [] (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) h) _
      (fun ev hev => by cases hev)

theorem chainUnderlyingSegments_length (Rs : List StoredArcState) (segs : List (List Event))
    (h : ∀ seg ∈ segs, ∀ ev ∈ seg, ev.Lawful (chainRecord R₀ Rs)) :
    (chainUnderlyingSegments R₀ o₀ ov₀ Rs segs h).length = segs.length := by
  induction segs with
  | nil => rfl
  | cons seg segs ih => exact congrArg (· + 1) (ih _)

theorem chainUnderlyingSegments_cons (Rs : List StoredArcState) (seg : List Event) (segs : List (List Event))
    (h : ∀ s ∈ seg :: segs, ∀ ev ∈ s, ev.Lawful (chainRecord R₀ Rs)) :
    chainUnderlyingSegments R₀ o₀ ov₀ Rs (seg :: segs) h =
      chainUnderlyingEvents R₀ o₀ ov₀ Rs seg (h seg List.mem_cons_self) ::
        chainUnderlyingSegments R₀ o₀ ov₀ Rs segs (fun s hs => h s (List.mem_cons_of_mem _ hs)) := rfl

/-- **Caller-supplied stage and phase boundaries are kept**: the translation of a segmented footprint is the
concatenation, in order, of its segments' translations — one translated segment per segment. -/
theorem chainUnderlyingEvents_flatten (Rs : List StoredArcState) (segs : List (List Event))
    (h : ∀ ev ∈ segs.flatten, ev.Lawful (chainRecord R₀ Rs))
    (hs : ∀ seg ∈ segs, ∀ ev ∈ seg, ev.Lawful (chainRecord R₀ Rs)) :
    chainUnderlyingEvents R₀ o₀ ov₀ Rs segs.flatten h = (chainUnderlyingSegments R₀ o₀ ov₀ Rs segs hs).flatten := by
  induction segs with
  | nil => exact chainUnderlyingEvents_empty R₀ o₀ ov₀ Rs h
  | cons seg segs ih =>
    exact (chainUnderlyingEvents_append R₀ o₀ ov₀ Rs seg segs.flatten h (hs seg List.mem_cons_self)
      (fun ev hev => h ev (List.mem_append.mpr (Or.inr hev)))).trans
      (congrArg (chainUnderlyingEvents R₀ o₀ ov₀ Rs seg (hs seg List.mem_cons_self) ++ ·)
        (ih (fun ev hev => h ev (List.mem_append.mpr (Or.inr hev))) (fun s hs' => hs s (List.mem_cons_of_mem _ hs'))))

/-- **Event provenance at the root, from the adapter operations** (positive depth). -/
theorem chainUnderlyingEvents_agrees_root (R₁ : StoredArcState) (rest : List StoredArcState) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ (R₁ :: rest))) :
    ∀ q, Event.query q ∈ chainUnderlyingEvents R₀ o₀ ov₀ (R₁ :: rest) evs h → q.AgreesWith R₀ o₀ ov₀ :=
  underlyingEvents_agrees_self R₀ o₀ ov₀ R₁ _ _

theorem chainUnderlyingEvents_agrees_self (Rs : List StoredArcState) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs))
    (hprov : ∀ q, Event.query q ∈ evs → q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs)) :
    ∀ q, Event.query q ∈ chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h → q.AgreesWith R₀ o₀ ov₀ := by
  cases Rs with
  | nil => exact hprov
  | cons R₁ rest => exact chainUnderlyingEvents_agrees_root R₀ o₀ ov₀ R₁ rest evs h

end Laws

/-! ## The one-depth accounting of the reviewed two-stage composition -/

/-- **The reviewed composed footprint is the one-depth chain accounting**: on the handed branch, the two-stage
packet footprint is the first stage's footprint, then the second stage's translated through the one-depth chain
`[H.state]` from the original record and oracles (the hand-off's adapters are that chain's terminal oracles). -/
theorem twoStagePackets_footprint_chain (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk1 pk2 : InputPacket) (P : TargetPayload)
    (hok : targetAvailable R D P = true)
    (hH : (stageRun R D o ov pk1).handoffResult o ov = some (handoff R D P hok o ov)) :
    (twoStagePackets R D o ov pk1 pk2).footprint = (stageRun R D o ov pk1).footprint ++
      chainUnderlyingEvents R o ov [(handoff R D P hok o ov).state]
        (stageRun (chainRecord R [(handoff R D P hok o ov).state]) (handoff R D P hok o ov).presentation
          (chainRotor R o [(handoff R D P hok o ov).state]) (chainVis R ov [(handoff R D P hok o ov).state]) pk2).footprint
        (stageRun_footprint_lawful _ _ _ _ pk2) :=
  (twoStagePackets_handed R D o ov pk1 pk2 _ hH).2.1

/-! ## A finite evaluator of the nested adapter calls -/

/-- One instrumented rotor level: on the level record's material its reconciled rotor with no question (the
reviewed `rotorAdapterQ` branch); elsewhere the INSTRUMENTED lower oracle, forwarded with its questions. -/
noncomputable def nestRotorQ (R : StoredArcState) (oQ : {c : Cell // ¬ R.Material c} → Rotor × List Query)
    (R' : StoredArcState) (c : {c : Cell // ¬ R'.Material c}) : Rotor × List Query :=
  if h : R.Material c.val then (R.materialRotor2 c.val h, []) else oQ ⟨c.val, h⟩

/-- One instrumented visitedness level: forced and stored cells answered by the level record with no question
(the reviewed `visAdapterQ` branches); elsewhere the instrumented lower oracle, forwarded with its questions. -/
noncomputable def nestVisQ (R : StoredArcState) (ovQ : {u : Cell // ¬ R.erase.NDom u} → Bool × List Query)
    (R' : StoredArcState) (u : {u : Cell // ¬ R'.erase.NDom u}) : Bool × List Query :=
  if ForcedVisited R u.val then (true, [])
  else if h : R.erase.NDom u.val then (R.erase.N ⟨u.val, h⟩, []) else ovQ ⟨u.val, h⟩

/-- The root of the instrumentation: the original rotor oracle's answer and the one question sent to it. -/
def rootRotorQ (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (c : {c : Cell // ¬ R.Material c}) :
    Rotor × List Query :=
  (o c, [.rotor c.val (o c)])

/-- The root of the instrumentation: the original visitedness oracle's answer and the one question sent to it. -/
def rootVisQ (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : {u : Cell // ¬ R.erase.NDom u}) :
    Bool × List Query :=
  (ov u, [.vis u.val (ov u)])

/-- The instrumented terminal rotor oracle of a chain over an instrumented root. -/
noncomputable def chainRotorQI : (R : StoredArcState) → ({c : Cell // ¬ R.Material c} → Rotor × List Query) →
    (Rs : List StoredArcState) → {c : Cell // ¬ (chainRecord R Rs).Material c} → Rotor × List Query
  | _, oQ, [] => oQ
  | R, oQ, R' :: rest => chainRotorQI R' (nestRotorQ R oQ R') rest

/-- The instrumented terminal visitedness oracle of a chain over an instrumented root. -/
noncomputable def chainVisQI : (R : StoredArcState) → ({u : Cell // ¬ R.erase.NDom u} → Bool × List Query) →
    (Rs : List StoredArcState) → {u : Cell // ¬ (chainRecord R Rs).erase.NDom u} → Bool × List Query
  | _, ovQ, [] => ovQ
  | R, ovQ, R' :: rest => chainVisQI R' (nestVisQ R ovQ R') rest

/-- **The instrumented nested rotor closure**: a call descends through the levels, answered by the first record
(from the top) whose material contains the cell, or else by the original oracle with one recorded question. -/
noncomputable def chainRotorQ (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (Rs : List StoredArcState) : {c : Cell // ¬ (chainRecord R₀ Rs).Material c} → Rotor × List Query :=
  chainRotorQI R₀ (rootRotorQ R₀ o₀) Rs

/-- **The instrumented nested visitedness closure.** -/
noncomputable def chainVisQ (R₀ : StoredArcState) (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (Rs : List StoredArcState) : {u : Cell // ¬ (chainRecord R₀ Rs).erase.NDom u} → Bool × List Query :=
  chainVisQI R₀ (rootVisQ R₀ ov₀) Rs

/-- The value of a terminal logical request: the nested closures' own value. -/
noncomputable def chainEvalRequest (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) :
    OracleRequest (chainRecord R₀ Rs) → OracleAnswer
  | .rotor c => .rotor (chainRotor R₀ o₀ Rs c)
  | .vis u => .vis (chainVis R₀ ov₀ Rs u)

/-- The instrumented evaluation of one terminal logical request through the nested calls: its value and the
ordered questions sent to the ORIGINAL oracles. -/
noncomputable def chainEvalRequestQ (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) :
    OracleRequest (chainRecord R₀ Rs) → OracleAnswer × List Query
  | .rotor c => (.rotor (chainRotorQ R₀ o₀ Rs c).1, (chainRotorQ R₀ o₀ Rs c).2)
  | .vis u => (.vis (chainVisQ R₀ ov₀ Rs u).1, (chainVisQ R₀ ov₀ Rs u).2)

/-- **The finite evaluator of the nested adapter calls**: the values of a terminal request list in order, and the
ordered questions sent to the original oracles (each request's, then the rest). -/
noncomputable def chainEvalRequests (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) :
    List (OracleRequest (chainRecord R₀ Rs)) → List OracleAnswer × List Query
  | [] => ([], [])
  | r :: rs => ((chainEvalRequestQ R₀ o₀ ov₀ Rs r).1 :: (chainEvalRequests R₀ o₀ ov₀ Rs rs).1,
      (chainEvalRequestQ R₀ o₀ ov₀ Rs r).2 ++ (chainEvalRequests R₀ o₀ ov₀ Rs rs).2)

/-- The logical query of a terminal request answered by the nested closures. -/
noncomputable def chainLogicalQuery (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) :
    OracleRequest (chainRecord R₀ Rs) → Query
  | .rotor c => .rotor c.val (chainRotor R₀ o₀ Rs c)
  | .vis u => .vis u.val (chainVis R₀ ov₀ Rs u)

/-- The logical transcript a terminal request list produces at the nested closures. -/
noncomputable def chainLogical (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState)
    (rs : List (OracleRequest (chainRecord R₀ Rs))) : List Query :=
  rs.map (chainLogicalQuery R₀ o₀ ov₀ Rs)

section Evaluator

/-! ### Branch laws of one instrumented level -/

theorem nestRotorQ_material (R : StoredArcState) (oQ : {c : Cell // ¬ R.Material c} → Rotor × List Query)
    (R' : StoredArcState) (c : {c : Cell // ¬ R'.Material c}) (h : R.Material c.val) :
    nestRotorQ R oQ R' c = (R.materialRotor2 c.val h, []) := by
  simp only [nestRotorQ, h, ↓reduceDIte]

theorem nestRotorQ_external (R : StoredArcState) (oQ : {c : Cell // ¬ R.Material c} → Rotor × List Query)
    (R' : StoredArcState) (c : {c : Cell // ¬ R'.Material c}) (h : ¬ R.Material c.val) :
    nestRotorQ R oQ R' c = oQ ⟨c.val, h⟩ := by
  simp only [nestRotorQ, h, ↓reduceDIte]

theorem nestVisQ_forced (R : StoredArcState) (ovQ : {u : Cell // ¬ R.erase.NDom u} → Bool × List Query)
    (R' : StoredArcState) (u : {u : Cell // ¬ R'.erase.NDom u}) (h : ForcedVisited R u.val) :
    nestVisQ R ovQ R' u = (true, []) := by
  simp only [nestVisQ, h, ↓reduceIte]

theorem nestVisQ_stored (R : StoredArcState) (ovQ : {u : Cell // ¬ R.erase.NDom u} → Bool × List Query)
    (R' : StoredArcState) (u : {u : Cell // ¬ R'.erase.NDom u}) (hf : ¬ ForcedVisited R u.val)
    (hn : R.erase.NDom u.val) : nestVisQ R ovQ R' u = (R.erase.N ⟨u.val, hn⟩, []) := by
  simp only [nestVisQ, hf, hn, ↓reduceIte, ↓reduceDIte]

theorem nestVisQ_external (R : StoredArcState) (ovQ : {u : Cell // ¬ R.erase.NDom u} → Bool × List Query)
    (R' : StoredArcState) (u : {u : Cell // ¬ R'.erase.NDom u}) (hf : ¬ ForcedVisited R u.val)
    (hn : ¬ R.erase.NDom u.val) : nestVisQ R ovQ R' u = ovQ ⟨u.val, hn⟩ := by
  simp only [nestVisQ, hf, hn, ↓reduceIte, ↓reduceDIte]

/-- **At the root, one instrumented level is the reviewed instrumented adapter.** -/
theorem nestRotorQ_root (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (R' : StoredArcState) :
    nestRotorQ R (rootRotorQ R o) R' = rotorAdapterQ R o R' := by
  funext c
  by_cases h : R.Material c.val
  · rw [nestRotorQ_material R _ R' c h, rotorAdapterQ_old_material R o R' c h]
  · rw [nestRotorQ_external R _ R' c h, rotorAdapterQ_external R o R' c h]
    rfl

theorem nestVisQ_root (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) :
    nestVisQ R (rootVisQ R ov) R' = visAdapterQ R ov R' := by
  funext u
  by_cases hf : ForcedVisited R u.val
  · rw [nestVisQ_forced R _ R' u hf, visAdapterQ_forced R ov R' u hf]
  · by_cases hn : R.erase.NDom u.val
    · rw [nestVisQ_stored R _ R' u hf hn, visAdapterQ_old_stored R ov R' u hf hn]
    · rw [nestVisQ_external R _ R' u hf hn, visAdapterQ_external R ov R' u hf hn]
      rfl

/-! ### Values: exact projection to the nested closures -/

theorem chainRotorQI_fst : ∀ (Rs : List StoredArcState) (R : StoredArcState)
    (oQ : {c : Cell // ¬ R.Material c} → Rotor × List Query) (o : {c : Cell // ¬ R.Material c} → Rotor),
    (∀ c, (oQ c).1 = o c) → ∀ c, (chainRotorQI R oQ Rs c).1 = chainRotor R o Rs c := by
  intro Rs
  induction Rs with
  | nil => intro R oQ o hv c; exact hv c
  | cons R' rest ih =>
    intro R oQ o hv c
    refine ih R' (nestRotorQ R oQ R') (rotorAdapter R o R') (fun c' => ?_) c
    by_cases hm : R.Material c'.val
    · rw [nestRotorQ_material R oQ R' c' hm, rotorAdapter_old_material R o R' c' hm]
    · rw [nestRotorQ_external R oQ R' c' hm, rotorAdapter_external R o R' c' hm]
      exact hv _

theorem chainVisQI_fst : ∀ (Rs : List StoredArcState) (R : StoredArcState)
    (ovQ : {u : Cell // ¬ R.erase.NDom u} → Bool × List Query) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool),
    (∀ u, (ovQ u).1 = ov u) → ∀ u, (chainVisQI R ovQ Rs u).1 = chainVis R ov Rs u := by
  intro Rs
  induction Rs with
  | nil => intro R ovQ ov hv u; exact hv u
  | cons R' rest ih =>
    intro R ovQ ov hv u
    refine ih R' (nestVisQ R ovQ R') (visAdapter R ov R') (fun u' => ?_) u
    by_cases hf : ForcedVisited R u'.val
    · rw [nestVisQ_forced R ovQ R' u' hf, visAdapter_forced R ov R' u' hf]
    · by_cases hn : R.erase.NDom u'.val
      · rw [nestVisQ_stored R ovQ R' u' hf hn, visAdapter_old_stored R ov R' u' hf hn]
      · rw [nestVisQ_external R ovQ R' u' hf hn, visAdapter_external R ov R' u' hf hn]
        exact hv _

/-- **Exact projection**: the instrumented nested rotor closure returns the nested closure's value. -/
theorem chainRotorQ_fst (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) (Rs : List StoredArcState)
    (c : {c : Cell // ¬ (chainRecord R₀ Rs).Material c}) : (chainRotorQ R₀ o₀ Rs c).1 = chainRotor R₀ o₀ Rs c :=
  chainRotorQI_fst Rs R₀ (rootRotorQ R₀ o₀) o₀ (fun _ => rfl) c

theorem chainVisQ_fst (R₀ : StoredArcState) (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState)
    (u : {u : Cell // ¬ (chainRecord R₀ Rs).erase.NDom u}) : (chainVisQ R₀ ov₀ Rs u).1 = chainVis R₀ ov₀ Rs u :=
  chainVisQI_fst Rs R₀ (rootVisQ R₀ ov₀) ov₀ (fun _ => rfl) u

/-! ### Transcripts: the levels commute with one reviewed translation -/

/-- **Commutation of an instrumented chain with one reviewed level**: if the instrumented oracle `B` records the
one-level translation (R₁ → R₀) of the questions recorded by `A`, so does every chain built over them. -/
theorem chainRotorQI_translate (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (R₁ : StoredArcState) :
    ∀ (Rs : List StoredArcState) (R : StoredArcState) (A B : {c : Cell // ¬ R.Material c} → Rotor × List Query),
      (∀ c, ∀ q ∈ (A c).2, q.Lawful R₁) →
      (∀ c (hl : ∀ q ∈ (A c).2, q.Lawful R₁), (B c).2 = underlyingList R₀ o₀ ov₀ R₁ (A c).2 hl) →
      ∀ c, (∀ q ∈ (chainRotorQI R A Rs c).2, q.Lawful R₁) ∧
        ∀ hl : (∀ q ∈ (chainRotorQI R A Rs c).2, q.Lawful R₁),
          (chainRotorQI R B Rs c).2 = underlyingList R₀ o₀ ov₀ R₁ (chainRotorQI R A Rs c).2 hl := by
  intro Rs
  induction Rs with
  | nil => intro R A B hA hB c; exact ⟨hA c, hB c⟩
  | cons R' rest ih =>
    intro R A B hA hB c
    refine ih R' (nestRotorQ R A R') (nestRotorQ R B R') ?_ ?_ c
    · intro c' q hq
      by_cases hm : R.Material c'.val
      · rw [nestRotorQ_material R A R' c' hm] at hq
        cases hq
      · rw [nestRotorQ_external R A R' c' hm] at hq
        exact hA _ q hq
    · intro c' hl
      by_cases hm : R.Material c'.val
      · rw [nestRotorQ_material R B R' c' hm]
        exact (underlyingList_of_eq_nil R₀ o₀ ov₀ R₁ _ (by rw [nestRotorQ_material R A R' c' hm]) hl).symm
      · rw [nestRotorQ_external R B R' c' hm]
        exact (hB _ (hA _)).trans
          (underlyingList_congr R₀ o₀ ov₀ R₁ _ _ (by rw [nestRotorQ_external R A R' c' hm]) _ _)

theorem chainVisQI_translate (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (R₁ : StoredArcState) :
    ∀ (Rs : List StoredArcState) (R : StoredArcState) (A B : {u : Cell // ¬ R.erase.NDom u} → Bool × List Query),
      (∀ u, ∀ q ∈ (A u).2, q.Lawful R₁) →
      (∀ u (hl : ∀ q ∈ (A u).2, q.Lawful R₁), (B u).2 = underlyingList R₀ o₀ ov₀ R₁ (A u).2 hl) →
      ∀ u, (∀ q ∈ (chainVisQI R A Rs u).2, q.Lawful R₁) ∧
        ∀ hl : (∀ q ∈ (chainVisQI R A Rs u).2, q.Lawful R₁),
          (chainVisQI R B Rs u).2 = underlyingList R₀ o₀ ov₀ R₁ (chainVisQI R A Rs u).2 hl := by
  intro Rs
  induction Rs with
  | nil => intro R A B hA hB u; exact ⟨hA u, hB u⟩
  | cons R' rest ih =>
    intro R A B hA hB u
    refine ih R' (nestVisQ R A R') (nestVisQ R B R') ?_ ?_ u
    · intro u' q hq
      by_cases hf : ForcedVisited R u'.val
      · rw [nestVisQ_forced R A R' u' hf] at hq
        cases hq
      · by_cases hn : R.erase.NDom u'.val
        · rw [nestVisQ_stored R A R' u' hf hn] at hq
          cases hq
        · rw [nestVisQ_external R A R' u' hf hn] at hq
          exact hA _ q hq
    · intro u' hl
      by_cases hf : ForcedVisited R u'.val
      · rw [nestVisQ_forced R B R' u' hf]
        exact (underlyingList_of_eq_nil R₀ o₀ ov₀ R₁ _ (by rw [nestVisQ_forced R A R' u' hf]) hl).symm
      · by_cases hn : R.erase.NDom u'.val
        · rw [nestVisQ_stored R B R' u' hf hn]
          exact (underlyingList_of_eq_nil R₀ o₀ ov₀ R₁ _ (by rw [nestVisQ_stored R A R' u' hf hn]) hl).symm
        · rw [nestVisQ_external R B R' u' hf hn]
          exact (hB _ (hA _)).trans
            (underlyingList_congr R₀ o₀ ov₀ R₁ _ _ (by rw [nestVisQ_external R A R' u' hf hn]) _ _)

/-- **The rotor evaluator's transcript is the translation** of the logical query its request produces. -/
theorem chainRotorQ_snd : ∀ (Rs : List StoredArcState) (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (c : {c : Cell // ¬ (chainRecord R₀ Rs).Material c})
    (h : ∀ q ∈ [Query.rotor c.val (chainRotor R₀ o₀ Rs c)], q.Lawful (chainRecord R₀ Rs)),
    (chainRotorQ R₀ o₀ Rs c).2 = chainUnderlying R₀ o₀ ov₀ Rs [.rotor c.val (chainRotor R₀ o₀ Rs c)] h := by
  intro Rs
  induction Rs with
  | nil => intro R₀ o₀ ov₀ c h; rfl
  | cons R₁ rest ih =>
    intro R₀ o₀ ov₀ c h
    have hA : ∀ (c' : {c : Cell // ¬ R₁.Material c}), ∀ q ∈ (rootRotorQ R₁ (rotorAdapter R₀ o₀ R₁) c').2, q.Lawful R₁ := by
      intro c' q hq
      have hq' : q ∈ [Query.rotor c'.val (rotorAdapter R₀ o₀ R₁ c')] := hq
      rw [List.mem_singleton] at hq'
      subst hq'
      exact c'.property
    have hB : ∀ (c' : {c : Cell // ¬ R₁.Material c}) (hl : ∀ q ∈ (rootRotorQ R₁ (rotorAdapter R₀ o₀ R₁) c').2, q.Lawful R₁),
        (nestRotorQ R₀ (rootRotorQ R₀ o₀) R₁ c').2 =
          underlyingList R₀ o₀ ov₀ R₁ (rootRotorQ R₁ (rotorAdapter R₀ o₀ R₁) c').2 hl := by
      intro c' hl
      rw [nestRotorQ_root]
      show (rotorAdapterQ R₀ o₀ R₁ c').2 =
        underlyingOf R₀ o₀ ov₀ R₁ (.rotor c'.val (rotorAdapter R₀ o₀ R₁ c')) c'.property ++ []
      exact (List.append_nil _).symm
    obtain ⟨hl, htr⟩ := chainRotorQI_translate R₀ o₀ ov₀ R₁ rest R₁ (rootRotorQ R₁ (rotorAdapter R₀ o₀ R₁))
      (nestRotorQ R₀ (rootRotorQ R₀ o₀) R₁) hA hB c
    exact (htr hl).trans (underlyingList_congr R₀ o₀ ov₀ R₁ _ _ (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) c h) _ _)

/-- **The visitedness evaluator's transcript is the translation** of the logical query its request produces. -/
theorem chainVisQ_snd : ∀ (Rs : List StoredArcState) (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (u : {u : Cell // ¬ (chainRecord R₀ Rs).erase.NDom u})
    (h : ∀ q ∈ [Query.vis u.val (chainVis R₀ ov₀ Rs u)], q.Lawful (chainRecord R₀ Rs)),
    (chainVisQ R₀ ov₀ Rs u).2 = chainUnderlying R₀ o₀ ov₀ Rs [.vis u.val (chainVis R₀ ov₀ Rs u)] h := by
  intro Rs
  induction Rs with
  | nil => intro R₀ o₀ ov₀ u h; rfl
  | cons R₁ rest ih =>
    intro R₀ o₀ ov₀ u h
    have hA : ∀ (u' : {u : Cell // ¬ R₁.erase.NDom u}), ∀ q ∈ (rootVisQ R₁ (visAdapter R₀ ov₀ R₁) u').2, q.Lawful R₁ := by
      intro u' q hq
      have hq' : q ∈ [Query.vis u'.val (visAdapter R₀ ov₀ R₁ u')] := hq
      rw [List.mem_singleton] at hq'
      subst hq'
      exact u'.property
    have hB : ∀ (u' : {u : Cell // ¬ R₁.erase.NDom u}) (hl : ∀ q ∈ (rootVisQ R₁ (visAdapter R₀ ov₀ R₁) u').2, q.Lawful R₁),
        (nestVisQ R₀ (rootVisQ R₀ ov₀) R₁ u').2 =
          underlyingList R₀ o₀ ov₀ R₁ (rootVisQ R₁ (visAdapter R₀ ov₀ R₁) u').2 hl := by
      intro u' hl
      rw [nestVisQ_root]
      show (visAdapterQ R₀ ov₀ R₁ u').2 =
        underlyingOf R₀ o₀ ov₀ R₁ (.vis u'.val (visAdapter R₀ ov₀ R₁ u')) u'.property ++ []
      exact (List.append_nil _).symm
    obtain ⟨hl, htr⟩ := chainVisQI_translate R₀ o₀ ov₀ R₁ rest R₁ (rootVisQ R₁ (visAdapter R₀ ov₀ R₁))
      (nestVisQ R₀ (rootVisQ R₀ ov₀) R₁) hA hB u
    exact (htr hl).trans (underlyingList_congr R₀ o₀ ov₀ R₁ _ _ (ih R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) u h) _ _)

variable (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
  (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState)

theorem chainLogicalQuery_lawful (r : OracleRequest (chainRecord R₀ Rs)) :
    (chainLogicalQuery R₀ o₀ ov₀ Rs r).Lawful (chainRecord R₀ Rs) := by
  cases r with
  | rotor c => exact c.property
  | vis u => exact u.property

/-- The logical query of a request carries the nested closures' own answer. -/
theorem chainLogicalQuery_agrees (r : OracleRequest (chainRecord R₀ Rs)) :
    (chainLogicalQuery R₀ o₀ ov₀ Rs r).AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) := by
  cases r with
  | rotor c => intro _; rfl
  | vis u => intro _; rfl

theorem chainLogicalQuery_singleton_lawful (r : OracleRequest (chainRecord R₀ Rs)) :
    ∀ q ∈ [chainLogicalQuery R₀ o₀ ov₀ Rs r], q.Lawful (chainRecord R₀ Rs) := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  exact chainLogicalQuery_lawful R₀ o₀ ov₀ Rs r

theorem chainLogical_lawful (rs : List (OracleRequest (chainRecord R₀ Rs))) :
    ∀ q ∈ chainLogical R₀ o₀ ov₀ Rs rs, q.Lawful (chainRecord R₀ Rs) := by
  intro q hq
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
  exact chainLogicalQuery_lawful R₀ o₀ ov₀ Rs r

theorem chainLogical_agrees (rs : List (OracleRequest (chainRecord R₀ Rs))) :
    ∀ q ∈ chainLogical R₀ o₀ ov₀ Rs rs, q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) := by
  intro q hq
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
  exact chainLogicalQuery_agrees R₀ o₀ ov₀ Rs r

theorem chainLogical_length (rs : List (OracleRequest (chainRecord R₀ Rs))) :
    (chainLogical R₀ o₀ ov₀ Rs rs).length = rs.length := by
  simp [chainLogical]

/-- **Exact projection**, one request: the evaluator's value is the nested closures' value. -/
theorem chainEvalRequestQ_fst (r : OracleRequest (chainRecord R₀ Rs)) :
    (chainEvalRequestQ R₀ o₀ ov₀ Rs r).1 = chainEvalRequest R₀ o₀ ov₀ Rs r := by
  cases r with
  | rotor c => exact congrArg OracleAnswer.rotor (chainRotorQ_fst R₀ o₀ Rs c)
  | vis u => exact congrArg OracleAnswer.vis (chainVisQ_fst R₀ ov₀ Rs u)

/-- **The transcript**, one request: the translation of the logical query the request produces. -/
theorem chainEvalRequestQ_snd (r : OracleRequest (chainRecord R₀ Rs)) :
    (chainEvalRequestQ R₀ o₀ ov₀ Rs r).2 =
      chainUnderlying R₀ o₀ ov₀ Rs [chainLogicalQuery R₀ o₀ ov₀ Rs r] (chainLogicalQuery_singleton_lawful R₀ o₀ ov₀ Rs r) := by
  cases r with
  | rotor c => exact chainRotorQ_snd Rs R₀ o₀ ov₀ c _
  | vis u => exact chainVisQ_snd Rs R₀ o₀ ov₀ u _

theorem chainEvalRequests_nil : chainEvalRequests R₀ o₀ ov₀ Rs [] = ([], []) := rfl

theorem chainEvalRequests_cons (r : OracleRequest (chainRecord R₀ Rs)) (rs : List (OracleRequest (chainRecord R₀ Rs))) :
    chainEvalRequests R₀ o₀ ov₀ Rs (r :: rs) =
      ((chainEvalRequestQ R₀ o₀ ov₀ Rs r).1 :: (chainEvalRequests R₀ o₀ ov₀ Rs rs).1,
        (chainEvalRequestQ R₀ o₀ ov₀ Rs r).2 ++ (chainEvalRequests R₀ o₀ ov₀ Rs rs).2) := rfl

/-- **Values of the evaluator**: the nested closures' values, in request order. -/
theorem chainEvalRequests_fst (rs : List (OracleRequest (chainRecord R₀ Rs))) :
    (chainEvalRequests R₀ o₀ ov₀ Rs rs).1 = rs.map (chainEvalRequest R₀ o₀ ov₀ Rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [chainEvalRequests_cons, List.map_cons, ← ih, chainEvalRequestQ_fst]

/-- **Correspondence of the evaluator with the translation**: the questions the nested calls send to the original
oracles are the ordered translation of the logical transcript the requests produce. -/
theorem chainEvalRequests_snd (rs : List (OracleRequest (chainRecord R₀ Rs))) :
    (chainEvalRequests R₀ o₀ ov₀ Rs rs).2 =
      chainUnderlying R₀ o₀ ov₀ Rs (chainLogical R₀ o₀ ov₀ Rs rs) (chainLogical_lawful R₀ o₀ ov₀ Rs rs) := by
  induction rs with
  | nil => exact (chainUnderlying_transcript_nil R₀ o₀ ov₀ Rs _).symm
  | cons r rs ih =>
    exact (congr (congrArg (· ++ ·) (chainEvalRequestQ_snd R₀ o₀ ov₀ Rs r)) ih).trans
      (chainUnderlying_cons R₀ o₀ ov₀ Rs (chainLogicalQuery R₀ o₀ ov₀ Rs r) (chainLogical R₀ o₀ ov₀ Rs rs)
        (chainLogical_lawful R₀ o₀ ov₀ Rs (r :: rs))).symm

/-- With the terminal oracles' answers recorded, the logical transcript of its requests is the transcript itself. -/
theorem chainLogical_requestsOfQueries (ts : List Query) (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs))
    (hprov : ∀ q ∈ ts, q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs)) :
    chainLogical R₀ o₀ ov₀ Rs (requestsOfQueries (chainRecord R₀ Rs) ts h) = ts := by
  induction ts with
  | nil => rfl
  | cons q ts ih =>
    rw [requestsOfQueries_cons]
    show chainLogicalQuery R₀ o₀ ov₀ Rs (requestOfQuery (chainRecord R₀ Rs) q _) ::
      chainLogical R₀ o₀ ov₀ Rs (requestsOfQueries (chainRecord R₀ Rs) ts _) = q :: ts
    rw [ih _ (fun q' hq' => hprov q' (List.mem_cons_of_mem _ hq'))]
    have hq := hprov q List.mem_cons_self
    cases q with
    | rotor x r =>
      have hr : chainRotor R₀ o₀ Rs ⟨x, h _ List.mem_cons_self⟩ = r := hq _
      show Query.rotor x (chainRotor R₀ o₀ Rs ⟨x, h _ List.mem_cons_self⟩) :: ts = Query.rotor x r :: ts
      rw [hr]
    | vis u b =>
      have hb : chainVis R₀ ov₀ Rs ⟨u, h _ List.mem_cons_self⟩ = b := hq _
      show Query.vis u (chainVis R₀ ov₀ Rs ⟨u, h _ List.mem_cons_self⟩) :: ts = Query.vis u b :: ts
      rw [hb]

/-- **Execution faithfulness as a theorem**: the translation of a terminal transcript recording the terminal
oracles' answers IS the transcript of the finite evaluator of the nested adapter calls on its requests. -/
theorem chainUnderlying_eq_eval (ts : List Query) (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs))
    (hprov : ∀ q ∈ ts, q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs)) :
    chainUnderlying R₀ o₀ ov₀ Rs ts h = (chainEvalRequests R₀ o₀ ov₀ Rs (requestsOfQueries (chainRecord R₀ Rs) ts h)).2 := by
  rw [chainEvalRequests_snd]
  exact chainUnderlying_congr R₀ o₀ ov₀ Rs _ _ (chainLogical_requestsOfQueries R₀ o₀ ov₀ Rs ts h hprov).symm _ _

/-- **Execution faithfulness for event lists**: the questions of the translation of a terminal event list whose
recorded questions carry the terminal oracles' answers are the finite evaluator's transcript on the requests of its
logical questions — the nested adapter calls actually made, in order. -/
theorem chainUnderlyingEvents_eq_eval (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs))
    (hprov : ∀ q, Event.query q ∈ evs → q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs)) :
    eventQueries (chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h) =
      (chainEvalRequests R₀ o₀ ov₀ Rs
        (requestsOfQueries (chainRecord R₀ Rs) (eventQueries evs) (eventQueries_lawful _ evs h))).2 := by
  rw [eventQueries_chainUnderlyingEvents]
  exact chainUnderlying_eq_eval R₀ o₀ ov₀ Rs _ _ (fun q hq => hprov q ((mem_eventQueries evs q).mp hq))

/-- **The evaluator returns exactly the recorded answers** of such a transcript. -/
theorem chainEvalRequests_values (ts : List Query) (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs))
    (hprov : ∀ q ∈ ts, q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs)) :
    (chainEvalRequests R₀ o₀ ov₀ Rs (requestsOfQueries (chainRecord R₀ Rs) ts h)).1 = ts.map Query.answer := by
  rw [chainEvalRequests_fst]
  calc (requestsOfQueries (chainRecord R₀ Rs) ts h).map (chainEvalRequest R₀ o₀ ov₀ Rs)
      = (chainLogical R₀ o₀ ov₀ Rs (requestsOfQueries (chainRecord R₀ Rs) ts h)).map Query.answer := by
        unfold chainLogical
        rw [List.map_map]
        apply List.map_congr_left
        intro r _
        cases r <;> rfl
    _ = ts.map Query.answer := by rw [chainLogical_requestsOfQueries R₀ o₀ ov₀ Rs ts h hprov]

/-- The evaluator asks only lawful questions of the original oracles, and at most one per request. -/
theorem chainEvalRequests_lawful (rs : List (OracleRequest (chainRecord R₀ Rs))) :
    ∀ q ∈ (chainEvalRequests R₀ o₀ ov₀ Rs rs).2, q.Lawful R₀ := by
  rw [chainEvalRequests_snd]
  exact chainUnderlying_lawful R₀ o₀ ov₀ Rs _ _

theorem chainEvalRequests_length (rs : List (OracleRequest (chainRecord R₀ Rs))) :
    (chainEvalRequests R₀ o₀ ov₀ Rs rs).2.length ≤ rs.length := by
  rw [chainEvalRequests_snd]
  exact Nat.le_trans (chainUnderlying_length_le R₀ o₀ ov₀ Rs _ _) (Nat.le_of_eq (chainLogical_length R₀ o₀ ov₀ Rs rs))

/-- Every question of the evaluator carries the original oracle's own answer. -/
theorem chainEvalRequests_agrees_self (rs : List (OracleRequest (chainRecord R₀ Rs))) :
    ∀ q ∈ (chainEvalRequests R₀ o₀ ov₀ Rs rs).2, q.AgreesWith R₀ o₀ ov₀ := by
  rw [chainEvalRequests_snd]
  exact chainUnderlying_agrees_self R₀ o₀ ov₀ Rs _ _ (chainLogical_agrees R₀ o₀ ov₀ Rs rs)

/-- **At depth one the evaluator is the reviewed evaluator** of the re-entry adapters. -/
theorem chainEvalRequests_single (R₁ : StoredArcState) (rs : List (OracleRequest R₁)) :
    chainEvalRequests R₀ o₀ ov₀ [R₁] rs = evalRequests R₀ o₀ ov₀ R₁ rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have e : chainEvalRequestQ R₀ o₀ ov₀ [R₁] r = evalRequestQ R₀ o₀ ov₀ R₁ r := by
      cases r with
      | rotor c =>
        show (OracleAnswer.rotor (nestRotorQ R₀ (rootRotorQ R₀ o₀) R₁ c).1, (nestRotorQ R₀ (rootRotorQ R₀ o₀) R₁ c).2) =
          evalRequestQ R₀ o₀ ov₀ R₁ (.rotor c)
        rw [nestRotorQ_root]
        rfl
      | vis u =>
        show (OracleAnswer.vis (nestVisQ R₀ (rootVisQ R₀ ov₀) R₁ u).1, (nestVisQ R₀ (rootVisQ R₀ ov₀) R₁ u).2) =
          evalRequestQ R₀ o₀ ov₀ R₁ (.vis u)
        rw [nestVisQ_root]
        rfl
    have hc := congr (congrArg (fun (a : OracleAnswer × List Query) (b : List OracleAnswer × List Query) =>
      ((a.1 :: b.1, a.2 ++ b.2) : List OracleAnswer × List Query)) e) ih
    exact hc

end Evaluator

end TurmiteLean.Parity
