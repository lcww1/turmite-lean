import TurmiteLean.Parity.AdaptedScheduleCorrectness

/-!
# Closing the two interface omissions of the adapted schedule: whole-footprint timestamps and the
full-vector hand-off corollaries

The previous milestone (`AdaptedSchedule.lean`, `AdaptedScheduleCorrectness.lean`) reported two omissions. This
module closes them with wrappers and supporting proofs only; no reviewed definition or statement is changed.

* **Whole-footprint timestamps.** The reviewed per-receipt theorem `adaptedReceipt_timestamps` is lifted to the
  WHOLE logical event list of an adapted fold (`adaptedFold_events_timestamps`, through the ordered
  concatenation `adaptedTranscript_combined`) and to the WHOLE underlying event list (`adaptedFoldUnderlying_timestamps`,
  through the ordered accounting `adaptedFoldUnderlying_receipts`): every logical question carries a T_{i+2}
  value, every underlying question a T_i value that is also the T_{i+2} value, and every parity-input event the
  answer function's own value at its request. Nothing is re-executed. The corollaries keep the two kinds of
  input apart: in the dummy preparation every input event is `input req 0` — bookkeeping, not a crossing label,
  with no correctness premise (`adaptedPrepFootprint_timestamps`, `adaptedPrepUnderlying_timestamps`); in the
  completed full-vector and compressed interfaces an input event carries the supplied coordinate
  (`adaptedVectorFold_timestamps`, `adaptedCompressedFold_timestamps` and their underlying forms), which is the
  ACTUAL crossing parity at i+2 of its request under the vector premise (`adaptedVectorFold_inputs_actual`,
  `adaptedCompressedFold_inputs_actual`, logical and underlying). The chronological totals of both phases
  (`adaptedChronological_timestamps`, `adaptedChronologicalUnderlying_timestamps` for any answer function;
  `adaptedCompressedChronological_timestamps`, `adaptedCompressedChronologicalUnderlying_timestamps` for the
  compressed interface) list the answer timestamps of the questions and, separately, the preparation zeros and the
  completed-fold values.
* **Full-vector hand-off corollaries.** The reviewed `VecCorrect`-based results at a general R′
  (`adaptedVector_sound`, `adaptedVector_decisions_correct`, `adaptedVector_prov_history`,
  `adaptedVector_complete_correct`, `adaptedCompressedFold_eq_full_of_vecCorrect`) are restated at the
  AUTHENTIC handed state, R′'s realisation and the adapters' correctness DERIVED through `handoff_actual`, with
  the `VecCorrect σ₀ hb (i + 2)` premise on the adapted schedule and every upstream premise retained
  (`handoff_adaptedVector_sound`, `handoff_adaptedVector_decisions_correct`, `handoff_adaptedVector_prov_history`,
  `handoff_adaptedVector_complete_correct`, `handoff_adaptedVector_eq_compressed`, `handoff_adaptedVector_inputs_actual`).
  Soundness and conditional completeness stay separate: only `handoff_adaptedVector_complete_correct` carries the
  per-item period premise at T_{i+2}.

Not claimed: that a dummy zero is a crossing label, that supplied coordinates are correct without the vector
premise, or any statement about schedules other than the supplied adapted schedule at one fixed record.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Membership in ordered receipt concatenations -/

theorem mem_receiptDX_combined : ∀ (rs : List ReceiptDX) (ev : Event),
    ev ∈ ReceiptDX.combined rs ↔ ∃ rc ∈ rs, ev ∈ rc.result.events
  | [], ev => by
    constructor
    · intro h
      cases h
    · rintro ⟨rc, h, _⟩
      cases h
  | rc :: rs, ev => by
    show ev ∈ rc.result.events ++ ReceiptDX.combined rs ↔ _
    rw [List.mem_append, mem_receiptDX_combined rs ev]
    constructor
    · rintro (h | ⟨rc', hrc', h⟩)
      · exact ⟨rc, List.mem_cons_self .., h⟩
      · exact ⟨rc', List.mem_cons_of_mem _ hrc', h⟩
    · rintro ⟨rc', hrc', h⟩
      rcases List.mem_cons.mp hrc' with h' | h'
      · subst h'
        exact Or.inl h
      · exact Or.inr ⟨rc', h', h⟩

theorem mem_receiptsUnderlying (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) :
    ∀ (rs : List ReceiptDX) (h : ∀ rc ∈ rs, ∀ q ∈ rc.result.transcript, q.Lawful R') (ev : Event),
      ev ∈ receiptsUnderlying R o ov R' rs h → ∃ rc, ∃ hrc : rc ∈ rs, ev ∈ receiptUnderlying R o ov R' rc (h rc hrc)
  | [], _, ev, hev => by cases hev
  | rc :: rs, h, ev, hev => by
    rw [receiptsUnderlying_cons, List.mem_append] at hev
    rcases hev with hev | hev
    · exact ⟨rc, List.mem_cons_self .., hev⟩
    · obtain ⟨rc', hrc', hev'⟩ := mem_receiptsUnderlying R o ov R' rs _ ev hev
      exact ⟨rc', List.mem_cons_of_mem _ hrc', hev'⟩

/-! ## Whole-footprint timestamps of an adapted fold -/

section Timestamps
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Whole logical footprint of an adapted fold**: every question event carries a T_{i+2} value (from the
reviewed per-receipt theorem, through the ordered concatenation of the receipts' events), every input event
the answer function's own value at its request. Local adapter hypotheses only. -/
theorem adaptedFold_events_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ ev ∈ (adaptedFoldDX R o ov R' a items c).2.2,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R'.Material x ∧
        r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
      (∃ u b, ev = .query (.vis u b) ∧ ¬ R'.erase.NDom u ∧
        b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req v, ev = .input req v ∧ v = a req) := by
  intro ev hev
  cases ev with
  | input req v => exact Or.inr (Or.inr ⟨req, v, rfl, adaptedFold_input_value R o ov R' a items c req v hev⟩)
  | query q =>
    rw [adaptedTranscript_combined, mem_receiptDX_combined] at hev
    obtain ⟨rc, hrc, hev⟩ := hev
    rw [CompletedD.mem_events_query] at hev
    rcases (adaptedReceipt_timestamps hR hb o ho ov hov R' a items c rc hrc).1 q hev with
      ⟨x, r, rfl, hx, hr⟩ | ⟨u, b, rfl, hu, hb'⟩
    · exact Or.inl ⟨x, r, rfl, hx, hr⟩
    · exact Or.inr (Or.inl ⟨u, b, rfl, hu, hb'⟩)

/-- **Whole underlying footprint of an adapted fold**: every underlying question is lawful for the ORIGINAL
record and carries a T_i value that is also the T_{i+2} value (from the reviewed per-receipt theorem, through
the ordered accounting `adaptedFoldUnderlying_receipts`), every input event the answer function's own value. -/
theorem adaptedFoldUnderlying_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ ev ∈ adaptedFoldUnderlying R o ov R' a items c,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
      (∃ u v, ev = .query (.vis u v) ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req v, ev = .input req v ∧ v = a req) := by
  intro ev hev
  cases ev with
  | input req v =>
    have hl := (mem_underlyingEvents_input R o ov R' (adaptedFoldDX R o ov R' a items c).2.2
      (adaptedFold_logical_lawful R o ov R' a items c) req v).mp hev
    exact Or.inr (Or.inr ⟨req, v, rfl, adaptedFold_input_value R o ov R' a items c req v hl⟩)
  | query q =>
    rw [adaptedFoldUnderlying_receipts] at hev
    obtain ⟨rc, hrc, hev⟩ := mem_receiptsUnderlying R o ov R' _ _ _ hev
    unfold receiptUnderlying at hev
    rcases List.mem_append.mp hev with hq | hin
    · obtain ⟨q', hq', heq⟩ := List.mem_map.mp hq
      have hqq : q' = q := Event.query.inj heq
      subst hqq
      rcases (adaptedReceipt_timestamps hR hb o ho ov hov R' a items c rc hrc).2 q' hq' with
        ⟨x, r, rfl, hx, h1, h2⟩ | ⟨u, v, rfl, hu, hf, h1, h2⟩
      · exact Or.inl ⟨x, r, rfl, hx, h1, h2⟩
      · exact Or.inr (Or.inl ⟨u, v, rfl, hu, hf, h1, h2⟩)
    · exact absurd hin (query_not_mem_inputEvents _ q)

/-- **The dummy preparation, logical footprint**: every question carries a T_{i+2} value; every input event is
`input req 0` — a bookkeeping zero, not a crossing label (no label premise enters). -/
theorem adaptedPrepFootprint_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (items : List (DecisionContext × Nat)) :
    ∀ ev ∈ adaptedPrepFootprint R o ov R' items,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R'.Material x ∧
        r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
      (∃ u b, ev = .query (.vis u b) ∧ ¬ R'.erase.NDom u ∧
        b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req, ev = .input req 0) := by
  intro ev hev
  rcases adaptedFold_events_timestamps hR hb o ho ov hov R' dummyAnswer items CurveCache.empty ev hev with h | h | ⟨req, v, rfl, hv⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨req, by rw [hv]; rfl⟩)

/-- **The dummy preparation, underlying footprint**: every underlying question carries a T_i value that is also
the T_{i+2} value; every input event is the bookkeeping `input req 0`. -/
theorem adaptedPrepUnderlying_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (items : List (DecisionContext × Nat)) :
    ∀ ev ∈ adaptedPrepUnderlying R o ov R' items,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
      (∃ u v, ev = .query (.vis u v) ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req, ev = .input req 0) := by
  intro ev hev
  rcases adaptedFoldUnderlying_timestamps hR hb o ho ov hov R' dummyAnswer items CurveCache.empty ev hev with
    h | h | ⟨req, v, rfl, hv⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨req, by rw [hv]; rfl⟩)

/-- **The completed full-vector interface, logical footprint**: questions at T_{i+2}; every input event carries
the supplied coordinate decoded at its request. -/
theorem adaptedVectorFold_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (items : List (DecisionContext × Nat)) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) :
    ∀ ev ∈ (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).2.2,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R'.Material x ∧
        r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
      (∃ u b, ev = .query (.vis u b) ∧ ¬ R'.erase.NDom u ∧
        b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req v, ev = .input req v ∧ v = decode (adaptedScheduleD R o ov R' items) vec req) :=
  adaptedFold_events_timestamps hR hb o ho ov hov R' _ items CurveCache.empty

/-- The completed full-vector interface, underlying footprint. -/
theorem adaptedVectorUnderlying_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (items : List (DecisionContext × Nat)) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) :
    ∀ ev ∈ adaptedFoldUnderlying R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items CurveCache.empty,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
      (∃ u v, ev = .query (.vis u v) ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req v, ev = .input req v ∧ v = decode (adaptedScheduleD R o ov R' items) vec req) :=
  adaptedFoldUnderlying_timestamps hR hb o ho ov hov R' _ items CurveCache.empty

/-- **The completed compressed interface, logical footprint**: questions at T_{i+2}; every input event carries
the decoded compressed coordinate at its request. -/
theorem adaptedCompressedFold_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    ∀ ev ∈ (adaptedCompressedFold R o ov R' items w).2.2,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R'.Material x ∧
        r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
      (∃ u b, ev = .query (.vis u b) ∧ ¬ R'.erase.NDom u ∧
        b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req v, ev = .input req v ∧
        v = decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w) req) :=
  adaptedFold_events_timestamps hR hb o ho ov hov R' _ items CurveCache.empty

/-- The completed compressed interface, underlying footprint. -/
theorem adaptedCompressedUnderlying_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    ∀ ev ∈ adaptedFoldUnderlying R o ov R'
        (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
      (∃ u v, ev = .query (.vis u v) ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req v, ev = .input req v ∧
        v = decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w) req) :=
  adaptedFoldUnderlying_timestamps hR hb o ho ov hov R' _ items CurveCache.empty

/-- **The chronological total of both phases, logical, for any answer function**: every question carries a
T_{i+2} value; the inputs are of exactly two kinds, kept apart — bookkeeping zeros of the dummy preparation, the
answer function's own values in the completed fold. -/
theorem adaptedChronological_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    ∀ ev ∈ adaptedChronological R o ov R' a items,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R'.Material x ∧
        r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
      (∃ u b, ev = .query (.vis u b) ∧ ¬ R'.erase.NDom u ∧
        b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req, ev = .input req 0 ∧ ev ∈ adaptedPrepFootprint R o ov R' items) ∨
      (∃ req v, ev = .input req v ∧ ev ∈ (adaptedFoldDXFromEmpty R o ov R' a items).2.2 ∧ v = a req) := by
  intro ev hev
  unfold adaptedChronological at hev
  rcases List.mem_append.mp hev with h | h
  · rcases adaptedPrepFootprint_timestamps hR hb o ho ov hov R' items ev h with h1 | h1 | ⟨req, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨req, rfl, h⟩))
  · rcases adaptedFold_events_timestamps hR hb o ho ov hov R' a items CurveCache.empty ev h with h1 | h1 | ⟨req, v, rfl, hv⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr ⟨req, v, rfl, h, hv⟩))

/-- **The chronological total of both phases, underlying, for any answer function.** -/
theorem adaptedChronologicalUnderlying_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    ∀ ev ∈ adaptedChronologicalUnderlying R o ov R' a items,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
      (∃ u v, ev = .query (.vis u v) ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req, ev = .input req 0 ∧ ev ∈ adaptedPrepUnderlying R o ov R' items) ∨
      (∃ req v, ev = .input req v ∧ ev ∈ adaptedFoldUnderlying R o ov R' a items CurveCache.empty ∧ v = a req) := by
  intro ev hev
  unfold adaptedChronologicalUnderlying at hev
  rcases List.mem_append.mp hev with h | h
  · rcases adaptedPrepUnderlying_timestamps hR hb o ho ov hov R' items ev h with h1 | h1 | ⟨req, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨req, rfl, h⟩))
  · rcases adaptedFoldUnderlying_timestamps hR hb o ho ov hov R' a items CurveCache.empty ev h with h1 | h1 | ⟨req, v, rfl, hv⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr ⟨req, v, rfl, h, hv⟩))

/-- **The chronological total of the compressed interface, logical**: every question carries a T_{i+2} value;
the inputs are of exactly two kinds, kept apart — bookkeeping zeros of the dummy preparation, decoded
compressed coordinates of the completed fold. -/
theorem adaptedCompressedChronological_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    ∀ ev ∈ adaptedCompressedChronological R o ov R' items w,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R'.Material x ∧
        r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
      (∃ u b, ev = .query (.vis u b) ∧ ¬ R'.erase.NDom u ∧
        b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req, ev = .input req 0 ∧ ev ∈ adaptedPrepFootprint R o ov R' items) ∨
      (∃ req v, ev = .input req v ∧ ev ∈ (adaptedCompressedFold R o ov R' items w).2.2 ∧
        v = decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w) req) := by
  intro ev hev
  rw [adaptedCompressedChronological_eq] at hev
  rcases List.mem_append.mp hev with h | h
  · rcases adaptedPrepFootprint_timestamps hR hb o ho ov hov R' items ev h with h1 | h1 | ⟨req, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨req, rfl, h⟩))
  · rcases adaptedCompressedFold_timestamps hR hb o ho ov hov R' items w ev h with h1 | h1 | ⟨req, v, rfl, hv⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr ⟨req, v, rfl, h, hv⟩))

/-- **The chronological total of the compressed interface, underlying**: every underlying question carries a T_i
value that is also the T_{i+2} value; the inputs are the preparation zeros and the completed-fold coordinates,
kept apart. -/
theorem adaptedCompressedChronologicalUnderlying_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    ∀ ev ∈ adaptedCompressedChronologicalUnderlying R o ov R' items w,
      (∃ x r, ev = .query (.rotor x r) ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
      (∃ u v, ev = .query (.vis u v) ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) ∨
      (∃ req, ev = .input req 0 ∧ ev ∈ adaptedPrepUnderlying R o ov R' items) ∨
      (∃ req v, ev = .input req v ∧
        ev ∈ adaptedFoldUnderlying R o ov R'
          (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty ∧
        v = decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w) req) := by
  intro ev hev
  rw [adaptedCompressedChronologicalUnderlying_eq] at hev
  rcases List.mem_append.mp hev with h | h
  · rcases adaptedPrepUnderlying_timestamps hR hb o ho ov hov R' items ev h with h1 | h1 | ⟨req, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨req, rfl, h⟩))
  · rcases adaptedCompressedUnderlying_timestamps hR hb o ho ov hov R' items w ev h with h1 | h1 | ⟨req, v, rfl, hv⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr ⟨req, v, rfl, h, hv⟩))

/-- An input event of an adapted fold is the recorded input of one of its receipts: its request is a request
the fold actually emits. -/
theorem adaptedFold_input_mem_requests (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ (adaptedFoldDX R o ov R' a items c).2.2) :
    req ∈ ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1 := by
  rw [adaptedTranscript_combined, mem_receiptDX_combined] at h
  obtain ⟨rc, hrc, h⟩ := h
  rw [CompletedD.mem_events_input] at h
  exact (mem_requestsD_iff _ req).mpr ⟨rc, hrc, v, h⟩

/-- **Under the vector premise the completed inputs are actual crossing labels**: with `VecCorrect` at i+2 on the
adapted schedule, every input event of the completed full-vector fold carries the actual crossing parity at
i+2 of its request's entry — logical and underlying footprints alike. -/
theorem adaptedVectorFold_inputs_actual (hb : BlockAligned σ₀) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (hvec : VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) vec) (req : ParityRequest) (v : Parity) :
    (Event.input req v ∈ (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).2.2 →
      v = historyParity σ₀ hb (i + 2) req.entry) ∧
    (Event.input req v ∈ adaptedFoldUnderlying R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items CurveCache.empty →
      v = historyParity σ₀ hb (i + 2) req.entry) := by
  have hlog : Event.input req v ∈ (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).2.2 →
      v = historyParity σ₀ hb (i + 2) req.entry := by
    intro h
    have hv := adaptedFold_input_value R o ov R' _ items CurveCache.empty req v h
    have hreq := adaptedFold_input_mem_requests R o ov R' _ items CurveCache.empty req v h
    have hc := adaptedAnswersCorrectOn_of_vec hb o ov R' items vec hvec req hreq
    rw [hv]
    exact hc.symm
  refine ⟨hlog, fun h => hlog ?_⟩
  exact (mem_underlyingEvents_input R o ov R' _ (adaptedFold_logical_lawful R o ov R' _ items CurveCache.empty) req v).mp h

/-- **The same for the compressed interface** under compressed correctness at i+2 and the local geometry (the
expanded vector is then `VecCorrect`, `adaptedVecCorrect_of_compCorrect`). -/
theorem adaptedCompressedFold_inputs_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hw : CompCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) w) (req : ParityRequest) (v : Parity) :
    (Event.input req v ∈ (adaptedCompressedFold R o ov R' items w).2.2 → v = historyParity σ₀ hb (i + 2) req.entry) ∧
    (Event.input req v ∈ adaptedFoldUnderlying R o ov R'
        (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty →
      v = historyParity σ₀ hb (i + 2) req.entry) :=
  adaptedVectorFold_inputs_actual hb R o ov R' items (expand (adaptedScheduleD R o ov R' items) w)
    (adaptedVecCorrect_of_compCorrect hR hb hρ o ho ov R' hR' items w hw) req v

end Timestamps

/-! ## The full-vector interface at the authentic handed state -/

section Handoff
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **The authentic hand-off: soundness of the adapted FULL-VECTOR interface at i+2**, with valid supplied
contexts at i+2 and `VecCorrect σ₀ hb (i + 2)` on the adapted schedule; R′'s realisation and the adapters'
correctness DERIVED through `handoff_actual`, every upstream premise retained. -/
theorem handoff_adaptedVector_sound {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (hbudget11 : ∀ x ∈ node11Items R D (node10Run R D o b ov b7 w b9) b11,
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      handoffOf R D o ov (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)) =
          .handed (.assembled (node11RunOf R D o b ov b7 w b9 b11 w11) P hok) P hok (handoff R D P hok o ov) ∧
        ∀ (items : List (DecisionContext × Nat)), (∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) →
          ∀ (vec : Fin (adaptedScheduleD R o ov (handoff R D P hok o ov).state items).length → Parity),
            VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec →
              (∀ rc ∈ (adaptedFoldDXFromEmpty R o ov (handoff R D P hok o ov).state
                  (decode (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec) items).1,
                CurveCache.Sound σ₀ hb (i + 2) rc.cacheBefore ∧ rc.cacheBefore.KeysEntry ∧ ValidContext σ₀ (i + 2) rc.ctx ∧
                CurveCache.Sound σ₀ hb (i + 2) rc.result.cache ∧
                ∀ v, rc.result.value = some v →
                  historyParity σ₀ hb (i + 2) rc.ctx.start = v ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v) ∧
              CurveCache.Sound σ₀ hb (i + 2) (adaptedFoldDXFromEmpty R o ov (handoff R D P hok o ov).state
                (decode (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec) items).2.1 ∧
              (adaptedFoldDXFromEmpty R o ov (handoff R D P hok o ov).state
                (decode (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec) items).2.1.KeysEntry := by
  obtain ⟨P, hok, hout, hreal, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  exact ⟨P, hok, hout, fun items hvalid vec hvec => adaptedVector_sound hR hb hi hρ o ho ov hov _ hreal items hvalid vec hvec⟩

/-- **The authentic hand-off: decision correctness of the adapted full-vector interface at i+2.** -/
theorem handoff_adaptedVector_decisions_correct {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (hi : i % 2 = 1) (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (hbudget11 : ∀ x ∈ node11Items R D (node10Run R D o b ov b7 w b9) b11,
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      handoffOf R D o ov (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)) =
          .handed (.assembled (node11RunOf R D o b ov b7 w b9 b11 w11) P hok) P hok (handoff R D P hok o ov) ∧
        ∀ (items : List (DecisionContext × Nat)), (∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) →
          ∀ (vec : Fin (adaptedScheduleD R o ov (handoff R D P hok o ov).state items).length → Parity),
            VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec →
              ∀ rc ∈ (adaptedFoldDXFromEmpty R o ov (handoff R D P hok o ov).state
                  (decode (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec) items).1, ∀ v,
                rc.result.value = some v → decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v := by
  obtain ⟨P, hok, hout, hreal, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  exact ⟨P, hok, hout, fun items hvalid vec hvec =>
    adaptedVector_decisions_correct hR hb hi hρ o ho ov hov _ hreal items hvalid vec hvec⟩

/-- **The authentic hand-off: every derived label of the adapted full-vector fold is the actual crossing parity
of its key at i+2.** -/
theorem handoff_adaptedVector_prov_history {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (hi : i % 2 = 1) (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (hbudget11 : ∀ x ∈ node11Items R D (node10Run R D o b ov b7 w b9) b11,
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      handoffOf R D o ov (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)) =
          .handed (.assembled (node11RunOf R D o b ov b7 w b9 b11 w11) P hok) P hok (handoff R D P hok o ov) ∧
        ∀ (items : List (DecisionContext × Nat)), (∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) →
          ∀ (vec : Fin (adaptedScheduleD R o ov (handoff R D P hok o ov).state items).length → Parity),
            VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec →
              ∀ {n : Nat} {k : LatticeHalfEdge} {v : Parity},
                ProvDX CurveCache.empty (adaptedFoldDXFromEmpty R o ov (handoff R D P hok o ov).state
                  (decode (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec) items).1 n k v →
                historyParity σ₀ hb (i + 2) k = v := by
  obtain ⟨P, hok, hout, hreal, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  refine ⟨P, hok, hout, ?_⟩
  intro items hvalid vec hvec n k v hprov
  exact adaptedVector_prov_history hR hb hi hρ o ho ov hov _ hreal items hvalid vec hvec hprov

/-- **The authentic hand-off: conditional completeness with correctness of the adapted full-vector interface**,
under the precise per-item period premise at T_{i+2} (stated with the handed rotor oracle). Soundness above
needs no such premise. -/
theorem handoff_adaptedVector_complete_correct {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (hi : i % 2 = 1) (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (hbudget11 : ∀ x ∈ node11Items R D (node10Run R D o b ov b7 w b9) b11,
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      handoffOf R D o ov (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)) =
          .handed (.assembled (node11RunOf R D o b ov b7 w b9 b11 w11) P hok) P hok (handoff R D P hok o ov) ∧
        ∀ (items : List (DecisionContext × Nat)), (∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) →
          ∀ (vec : Fin (adaptedScheduleD R o ov (handoff R D P hok o ov).state items).length → Parity),
            VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec →
            (∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀))
              (normalise (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor x.1.start), L.length ≤ x.2) →
              ∀ rc ∈ (adaptedFoldDXFromEmpty R o ov (handoff R D P hok o ov).state
                  (decode (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec) items).1,
                ∃ v, rc.result.value = some v ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v := by
  obtain ⟨P, hok, hout, hreal, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  exact ⟨P, hok, hout, fun items hvalid vec hvec hbud =>
    adaptedVector_complete_correct hR hb hi hρ o ho ov hov _ hreal items hvalid vec hvec hbud⟩

/-- **The authentic hand-off: a correct full vector and its compression give the same completed execution**, and
a correct full vector is the expansion of its compression (class-constancy derived at the handed state). -/
theorem handoff_adaptedVector_eq_compressed {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (hi : i % 2 = 1) (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (hbudget11 : ∀ x ∈ node11Items R D (node10Run R D o b ov b7 w b9) b11,
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      handoffOf R D o ov (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)) =
          .handed (.assembled (node11RunOf R D o b ov b7 w b9 b11 w11) P hok) P hok (handoff R D P hok o ov) ∧
        ∀ (items : List (DecisionContext × Nat))
          (vec : Fin (adaptedScheduleD R o ov (handoff R D P hok o ov).state items).length → Parity),
            VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec →
              adaptedCompressedFold R o ov (handoff R D P hok o ov).state items
                  (compress (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec) =
                adaptedFoldDXFromEmpty R o ov (handoff R D P hok o ov).state
                  (decode (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec) items ∧
              expand (adaptedScheduleD R o ov (handoff R D P hok o ov).state items)
                  (compress (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec) = vec := by
  obtain ⟨P, hok, hout, hreal, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  exact ⟨P, hok, hout, fun items vec hvec =>
    ⟨adaptedCompressedFold_eq_full_of_vecCorrect hR hb hρ o ho ov _ hreal items vec hvec,
      adaptedVecCorrect_expand_compress hR hb hρ o ho ov _ hreal items vec hvec⟩⟩

/-- **The authentic hand-off: the completed full-vector inputs are actual crossing labels at i+2** (logical and
underlying), under `VecCorrect` at i+2 — the dummy preparation's zeros are not covered and need no premise. -/
theorem handoff_adaptedVector_inputs_actual {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (hi : i % 2 = 1) (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (hbudget11 : ∀ x ∈ node11Items R D (node10Run R D o b ov b7 w b9) b11,
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      handoffOf R D o ov (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)) =
          .handed (.assembled (node11RunOf R D o b ov b7 w b9 b11 w11) P hok) P hok (handoff R D P hok o ov) ∧
        ∀ (items : List (DecisionContext × Nat))
          (vec : Fin (adaptedScheduleD R o ov (handoff R D P hok o ov).state items).length → Parity),
            VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec →
              ∀ (req : ParityRequest) (v : Parity),
                (Event.input req v ∈ (adaptedFoldDXFromEmpty R o ov (handoff R D P hok o ov).state
                    (decode (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec) items).2.2 →
                  v = historyParity σ₀ hb (i + 2) req.entry) ∧
                (Event.input req v ∈ adaptedFoldUnderlying R o ov (handoff R D P hok o ov).state
                    (decode (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec) items CurveCache.empty →
                  v = historyParity σ₀ hb (i + 2) req.entry) := by
  obtain ⟨P, hok, hout, _, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  exact ⟨P, hok, hout, fun items vec hvec req v => adaptedVectorFold_inputs_actual hb R o ov _ items vec hvec req v⟩

end Handoff

end TurmiteLean.Parity
