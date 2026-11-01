import TurmiteLean.Parity.IterationDeterminism

/-!
# Conditional actual-history soundness of every successful prefix of a finite packet-driven iteration

The runner of `PacketIteration.lean` takes no start, no history and no certificate. This module states, as SEPARATE
hypotheses, how its stages sit on ONE original trajectory from σ₀, and derives the correctness of every record it
actually produces.

* **The exposed one-stage theorem** (`stageRun_handoff_actual`): whatever hand-off a packet stage at a record
  realising T_i actually produces is the reviewed hand-off of its own assembled payload, its state realises
  T_{i+2}, its next presentation presents it, its retained oracles are correct at T_{i+2}, and i + 2 is odd — from
  the base hypotheses, the node-(7) period budgets and the schedule-scoped `CompCorrect` premises for the inputs
  the packet encodes. The node-(5) and node-(9) closures are DERIVED from the gates the successful stage passed
  (the reviewed `stageRun_completed_inv`, `allClosed_of_node7_ready`, `allClosed9_of_node11_ready`), as in the
  reviewed `twoStagePackets_sound`, and the conclusion is the reviewed `handed_actual`.
* **The semantic premises, kept apart from the runner.** `HandoffAtReturn σ₀ hb j h`: the hand-off's record
  realises T_j, j is odd, its presentation presents the record, its retained oracles are correct at T_j.
  `StageSoundAt σ₀ hb j h pk`: for the inputs the packet encodes AT THE HAND-OFF h — the domains and schedules
  generated there —, the node-(7) period budgets at T_j and `CompCorrect` of both vectors on their own schedules at
  index j. The iterated premise is conditional on reaching: it is required for the k-th packet only at the
  hand-off the run actually reached after k advances (`PacketTrace.reached`), at the absolute index i + 2k.
* **The theorem** (`runPackets_sound_reached`, `runPackets_sound`): from `RealisesArcs R₀ σ₀ i`, `BlockAligned σ₀`,
  odd i, `ReflInvariant σ₀`, `PresentsOld R₀ D` and correct original restricted oracles, every hand-off the run
  reaches after k advances satisfies `HandoffAtReturn σ₀ hb (i + 2 * k)`: every produced record R_k realises
  T_{i+2k}, its presentation presents it, its retained oracles are correct at T_{i+2k}, and i + 2k is odd; every
  produced prefix of the record chain satisfies `ChainRealises σ₀ i R₀`; the final hand-off is at T_{i+2·advances}.
  Nothing about an intermediate or final record is assumed. The induction never looks past the stage it is at, so a
  later failed stage cannot affect the earlier records (the conclusion quantifies over PRODUCED records only).
* **History.** σ₀, `lapIter`, `returnTime` and the walker states `W σ₀ ·` are the same objects at every stage and the
  indices are absolute: no history is restarted at a hand-off, and no visitedness or crossing count is reset.
* **Timestamps along the produced chain** (`runPackets_logical_timestamps`, `runPackets_segment_timestamps`,
  `runPackets_account_timestamps`): a stage-k logical question carries a T_{i+2k} answer; every question of the
  account that reaches the original oracles carries a T_i answer reconciled through every level it traversed —
  equal to the T_{i+2j} value for every j up to its stage's depth — by the reviewed `chainUnderlyingEvents_timestamps`.
  Parity coordinates keep their own stage-specific `CompCorrect` premises; nothing about parity inputs is derived
  beyond them.

Not claimed: completion of any stage (`IterationCompletion.lean` gives separate sufficient conditions); correctness of
arbitrary packet values; automatic budgets; execution on any trajectory; any packet population; infinite
iteration; autonomous stored-state evolution; a fixed finite state space; bounded memory; residual elimination;
eventual highway behaviour; Addendum 4.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The exposed one-stage packet hand-off theorem -/

section OneStage
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **The one-stage packet hand-off theorem.** At a record realising T_i, under the base hypotheses and, for the
inputs the packet encodes, the node-(7) period budgets and the schedule-scoped `CompCorrect` premises: whatever
hand-off the packet stage actually produces is the reviewed hand-off of its own assembled payload; its state
realises T_{i+2}; its presentation presents it; its retained oracles are correct at T_{i+2}; i + 2 is odd. The
node-(5) and node-(9) closures come from the gates the stage passed; the conclusion is the reviewed
`handed_actual`. -/
theorem stageRun_handoff_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (pk : InputPacket)
    (hbudget : ∀ s : StageInputs R D o ov, pk = s.toPacket →
      ∀ x ∈ s.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hw : ∀ s : StageInputs R D o ov, pk = s.toPacket → CompCorrect σ₀ hb i s.schedule7 s.w)
    (hw11 : ∀ s : StageInputs R D o ov, pk = s.toPacket → CompCorrect σ₀ hb i s.schedule11 s.w11)
    (H : Handoff) (hH : (stageRun R D o ov pk).handoffResult o ov = some H) :
    (∃ (P : TargetPayload) (hok : targetAvailable R D P = true), H = handoff R D P hok o ov) ∧
      RealisesArcs H.state σ₀ (i + 2) ∧ PresentsOld H.state H.presentation ∧
      RotorOracleCorrect σ₀ hb (i + 2) H.state H.rotor ∧ VisOracleCorrect σ₀ hb (i + 2) H.state.erase H.vis ∧
      (i + 2) % 2 = 1 := by
  obtain ⟨s₁, c, res, src, P, hok, h1, rfl⟩ := (StageOutcome.handoffResult_some_iff o ov _ H).mp hH
  obtain ⟨hpk, _, _, hasm1, hr7, _, hr11⟩ := stageRun_completed_inv R D o ov pk s₁ c res _ h1
  have hall : AllClosed (foldSites R o (siteListOf R D) s₁.b) := allClosed_of_node7_ready R D o s₁.b hr7
  have hall9 : AllClosed s₁.run9.receipts := allClosed9_of_node11_ready R D o ov s₁.b s₁.b7 s₁.w s₁.b9 hr11
  have hHo : s₁.handoffOutput.result = some (handoff R D P hok o ov) := by
    unfold StageInputs.handoffOutput
    rw [← hasm1]
    rfl
  obtain ⟨_, hreal, hpres, hrot, hvis, hodd⟩ := handed_actual hR hb hi hρ hD o ho ov hov s₁ hall (hw s₁ hpk)
    (hbudget s₁ hpk) hall9 (hw11 s₁ hpk) _ hHo
  exact ⟨⟨P, hok, rfl⟩, hreal, hpres, hrot, hvis, hodd⟩

end OneStage

/-! ## The semantic premises, separate from the runner -/

/-- **A hand-off at an absolute return**: its record realises T_j of the ONE original trajectory from σ₀, j is
odd, its presentation presents the record, and its retained oracles are correct at T_j. -/
def HandoffAtReturn (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) : Prop :=
  RealisesArcs h.state σ₀ j ∧ j % 2 = 1 ∧ PresentsOld h.state h.presentation ∧
    RotorOracleCorrect σ₀ hb j h.state h.rotor ∧ VisOracleCorrect σ₀ hb j h.state.erase h.vis

/-- **The per-stage soundness premises at a reached hand-off**: for the inputs the packet encodes at the domains and
schedules generated AT THAT HAND-OFF, the node-(7) period budgets at T_j and `CompCorrect` of the node-(7) and
node-(11) vectors on their own schedules at index j. No closure, no completion, no gate. -/
def StageSoundAt (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) (pk : InputPacket) : Prop :=
  ∀ s : StageInputs h.state h.presentation h.rotor h.vis, pk = s.toPacket →
    (∀ x ∈ s.items7, ∃ L : CurvePeriod (tiling (lapIter j σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2) ∧
      CompCorrect σ₀ hb j s.schedule7 s.w ∧ CompCorrect σ₀ hb j s.schedule11 s.w11

section AtReturn
variable {σ₀ : SymbolField} (hb : BlockAligned σ₀)

/-- The original data at T_i. -/
theorem handoffAtReturn_initial {R : StoredArcState} {D : List Cell} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hi : i % 2 = 1) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) : HandoffAtReturn σ₀ hb i (Handoff.initial R D o ov) :=
  ⟨hR, hi, hD, ho, hov⟩

/-- **One advance at an absolute return**: a stage at a hand-off at T_j, with its own soundness premises, hands on
a hand-off at T_{j+2} — the reviewed hand-off of its own payload. -/
theorem Handoff.next_atReturn (hρ : ReflInvariant σ₀) {j : Nat} {h : Handoff} {pk : InputPacket}
    (hh : HandoffAtReturn σ₀ hb j h) (hs : StageSoundAt σ₀ hb j h pk) {h' : Handoff} (hn : h.next pk = some h') :
    HandoffAtReturn σ₀ hb (j + 2) h' ∧
      ∃ (P : TargetPayload) (hok : targetAvailable h.state h.presentation P = true),
        h' = handoff h.state h.presentation P hok h.rotor h.vis := by
  obtain ⟨hR, hi, hD, ho, hov⟩ := hh
  obtain ⟨hpay, hreal, hpres, hrot, hvis, hodd⟩ := stageRun_handoff_actual hR hb hi hρ hD h.rotor ho h.vis hov pk
    (fun s hs' => (hs s hs').1) (fun s hs' => (hs s hs').2.1) (fun s hs' => (hs s hs').2.2) h' hn
  exact ⟨⟨hreal, hodd, hpres, hrot, hvis⟩, hpay⟩

end AtReturn

/-- The state of a reached hand-off is the terminal record of the chain produced so far. -/
theorem PacketTrace.reached_state_chain {h : Handoff} (t : PacketTrace h) (k : Nat) (h' : Handoff)
    (he : t.reached k = some h') : h'.state = chainRecord h.state (t.records.take k) :=
  congrArg Handoff.state (t.reached_chain k h' he)

/-! ## The iterated theorem -/

/-- **Soundness at every reached hand-off.** From a hand-off at T_j, with the per-stage soundness premises at
every hand-off the run reaches (the k-th at index j + 2k), every hand-off reached after k advances is at
T_{j+2k}. -/
theorem runPackets_sound_reached {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) :
    ∀ (pks : List InputPacket) (h : Handoff) (j : Nat), HandoffAtReturn σ₀ hb j h →
      (∀ k (hk : k < pks.length) (h' : Handoff), (runPackets h pks).reached k = some h' →
        StageSoundAt σ₀ hb (j + 2 * k) h' (pks[k]'hk)) →
      ∀ k (h' : Handoff), (runPackets h pks).reached k = some h' → HandoffAtReturn σ₀ hb (j + 2 * k) h' := by
  intro pks
  induction pks with
  | nil =>
    intro h j hh _ k h' he
    rw [runPackets_nil] at he
    cases k with
    | zero =>
      cases he
      have e : j + 2 * 0 = j := by omega
      rw [e]
      exact hh
    | succ k => cases he
  | cons pk rest ih =>
    intro h j hh hst k h' he
    cases hn : h.next pk with
    | none =>
      rw [runPackets_cons_none h pk rest hn] at he
      cases k with
      | zero =>
        cases he
        have e : j + 2 * 0 = j := by omega
        rw [e]
        exact hh
      | succ k => cases he
    | some h₁ =>
      rw [runPackets_cons_some h pk rest h₁ hn] at he hst
      cases k with
      | zero =>
        cases he
        have e : j + 2 * 0 = j := by omega
        rw [e]
        exact hh
      | succ k =>
        have hs0 : StageSoundAt σ₀ hb j h pk := by
          have := hst 0 (by simp) h (PacketTrace.reached_zero _)
          have e : j + 2 * 0 = j := by omega
          rw [e] at this
          exact this
        have hh₁ := (Handoff.next_atReturn hb hρ hh hs0 hn).1
        have hst' : ∀ k (hk : k < rest.length) (h' : Handoff), (runPackets h₁ rest).reached k = some h' →
            StageSoundAt σ₀ hb (j + 2 + 2 * k) h' (rest[k]'hk) := by
          intro k hk h' he'
          have := hst (k + 1) (by simp; omega) h' he'
          have e : j + 2 * (k + 1) = j + 2 + 2 * k := by omega
          rw [e] at this
          exact this
        have := ih h₁ (j + 2) hh₁ hst' k h' he
        have e : j + 2 * (k + 1) = j + 2 + 2 * k := by omega
        rw [e]
        exact this

section Main
variable {R₀ : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Conditional actual-history soundness of every successful prefix.** From `RealisesArcs R₀ σ₀ i`,
`BlockAligned σ₀`, odd i, `ReflInvariant σ₀`, `PresentsOld R₀ D` and correct original restricted oracles, with the
per-stage soundness premises at every hand-off the run reaches: every hand-off reached after k advances is at
T_{i+2k}; every produced hand-off — the k-th, 0-indexed, carrying R_{k+1} — is at T_{i+2(k+1)}; every produced
record realises its return; every produced prefix of the record chain satisfies `ChainRealises σ₀ i R₀`; and the
final hand-off is at T_{i+2·advances}. Nothing about an intermediate or final record is assumed; a stage that
failed later does not enter. -/
theorem runPackets_sound (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R₀ o)
    (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runPackets (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    (∀ k (h : Handoff), (runPackets (Handoff.initial R₀ D o ov) pks).reached k = some h →
        HandoffAtReturn σ₀ hb (i + 2 * k) h) ∧
      (∀ k (hk : k < (runPackets (Handoff.initial R₀ D o ov) pks).handoffs.length),
        HandoffAtReturn σ₀ hb (i + 2 * (k + 1)) ((runPackets (Handoff.initial R₀ D o ov) pks).handoffs[k])) ∧
      (∀ k (hk : k < (runPackets (Handoff.initial R₀ D o ov) pks).records.length),
        RealisesArcs ((runPackets (Handoff.initial R₀ D o ov) pks).records[k]) σ₀ (i + 2 * (k + 1))) ∧
      (∀ k ≤ (runPackets (Handoff.initial R₀ D o ov) pks).advances,
        ChainRealises σ₀ i R₀ ((runPackets (Handoff.initial R₀ D o ov) pks).records.take k)) ∧
      HandoffAtReturn σ₀ hb (i + 2 * (runPackets (Handoff.initial R₀ D o ov) pks).advances)
        (runPackets (Handoff.initial R₀ D o ov) pks).final := by
  have hreach := runPackets_sound_reached hb hρ pks (Handoff.initial R₀ D o ov) i
    (handoffAtReturn_initial hb hR hi hD o ho ov hov) hstages
  have hhand : ∀ k (hk : k < (runPackets (Handoff.initial R₀ D o ov) pks).handoffs.length),
      HandoffAtReturn σ₀ hb (i + 2 * (k + 1)) ((runPackets (Handoff.initial R₀ D o ov) pks).handoffs[k]) :=
    fun k hk => hreach (k + 1) _ ((runPackets (Handoff.initial R₀ D o ov) pks).reached_succ_handoffs k hk)
  refine ⟨hreach, hhand, ?_, ?_, hreach _ _ (runPackets (Handoff.initial R₀ D o ov) pks).reached_advances⟩
  · intro k hk
    have hk' : k < (runPackets (Handoff.initial R₀ D o ov) pks).handoffs.length := by
      unfold PacketTrace.records at hk
      rw [List.length_map] at hk
      exact hk
    have e : (runPackets (Handoff.initial R₀ D o ov) pks).records[k] =
        ((runPackets (Handoff.initial R₀ D o ov) pks).handoffs[k]'hk').state :=
      List.getElem_map Handoff.state
    rw [e]
    exact (hhand k hk').1
  · intro k hk
    rw [chainRealises_iff]
    intro j hj
    have hlen : ((runPackets (Handoff.initial R₀ D o ov) pks).records.take k).length = k := by
      rw [List.length_take, PacketTrace.records_length]
      omega
    have hjk : j ≤ k := hlen ▸ hj
    have hjadv : j ≤ (runPackets (Handoff.initial R₀ D o ov) pks).advances := Nat.le_trans hjk hk
    obtain ⟨hj', hsome⟩ := Option.isSome_iff_exists.mp
      (((runPackets (Handoff.initial R₀ D o ov) pks).reached_isSome j).mpr hjadv)
    have hst : hj'.state = chainRecord R₀ ((runPackets (Handoff.initial R₀ D o ov) pks).records.take j) :=
      (runPackets (Handoff.initial R₀ D o ov) pks).reached_state_chain j hj' hsome
    have hlev : chainLevel R₀ ((runPackets (Handoff.initial R₀ D o ov) pks).records.take k) j =
        chainRecord R₀ ((runPackets (Handoff.initial R₀ D o ov) pks).records.take j) := by
      unfold chainLevel
      rw [List.take_take, Nat.min_eq_left hjk]
    rw [hlev, ← hst]
    exact (hreach j hj' hsome).1

/-- The final hand-off is at T_{i+2·advances}, whether or not the run stopped. -/
theorem runPackets_final_sound (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runPackets (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    RealisesArcs (runPackets (Handoff.initial R₀ D o ov) pks).final.state σ₀
        (i + 2 * (runPackets (Handoff.initial R₀ D o ov) pks).advances) ∧
      (runPackets (Handoff.initial R₀ D o ov) pks).final.state =
        chainRecord R₀ (runPackets (Handoff.initial R₀ D o ov) pks).records ∧
      ChainRealises σ₀ i R₀ (runPackets (Handoff.initial R₀ D o ov) pks).records := by
  obtain ⟨_, _, _, hchain, hfin⟩ := runPackets_sound hR hb hi hρ hD o ho ov hov pks hstages
  have hc := hchain (runPackets (Handoff.initial R₀ D o ov) pks).advances (Nat.le_refl _)
  rw [← PacketTrace.records_length, List.take_length] at hc
  exact ⟨hfin.1, (runPackets (Handoff.initial R₀ D o ov) pks).final_state_chain, hc⟩

/-! ## Timestamps along the produced chain -/

/-- **Logical questions of the k-th stage carry T_{i+2k} answers**: every question recorded by the stage the run
executed at the hand-off reached after k advances is lawful there and answered with the T_{i+2k} value. -/
theorem runPackets_logical_timestamps (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runPackets (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    ∀ k (hk : k < pks.length) (h : Handoff), (runPackets (Handoff.initial R₀ D o ov) pks).reached k = some h →
      ∀ q, Event.query q ∈ (h.stage (pks[k]'hk)).footprint →
        (∃ x r, q = .rotor x r ∧ ¬ h.state.Material x ∧ r = rotorOf (lapIter (i + 2 * k) σ₀ x)) ∨
        (∃ u v, q = .vis u v ∧ ¬ h.state.erase.NDom u ∧
          v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * k))).visited u) := by
  intro k hk h he q hq
  obtain ⟨hreach, _⟩ := runPackets_sound hR hb hi hρ hD o ho ov hov pks hstages
  obtain ⟨_, _, _, ho', hov'⟩ := hreach k h he
  exact stageRun_query_timestamps hb h.rotor ho' h.vis hov' (pks[k]'hk) q hq

/-- The chain of a stage's view has its index as length. -/
theorem PacketTrace.view_chain_length {h : Handoff} (t : PacketTrace h) (v : StageView) (hv : v ∈ t.views) :
    v.chain.length = v.index := by
  obtain ⟨hr, hc, _, _⟩ := t.views_spec v hv
  have hle : v.index ≤ t.advances := (t.reached_isSome v.index).mp (by rw [hr]; rfl)
  rw [hc, List.length_take, PacketTrace.records_length]
  omega

/-- **Translated questions of every segment, reconciled through every level they traversed.** Every question of
the k-th stage's segment — the question sent to the ORIGINAL oracles — is a rotor question outside the material of
every level of the stage's chain, answered with the rotor at EVERY return T_{i+2j}, j ≤ k, or a visitedness
question outside dom(N) and off the forced cells of every non-terminal level and outside the terminal dom(N),
answered with the visited flag at every return T_{i+2j}, j ≤ k — the reviewed `chainUnderlyingEvents_timestamps`
with the chain's realisation DERIVED by `runPackets_sound`. -/
theorem runPackets_segment_timestamps (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runPackets (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    ∀ v ∈ (runPackets (Handoff.initial R₀ D o ov) pks).views,
      ∀ q', Event.query q' ∈ chainStageSegment R₀ o ov v.chain v.start.presentation v.packet →
        (∃ x r, q' = .rotor x r ∧ (∀ j ≤ v.chain.length, ¬ (chainLevel R₀ v.chain j).Material x) ∧
          ∀ j ≤ v.chain.length, r = rotorOf (lapIter (i + 2 * j) σ₀ x)) ∨
        (∃ u w, q' = .vis u w ∧
          (∀ j < v.chain.length, ¬ (chainLevel R₀ v.chain j).erase.NDom u ∧ ¬ ForcedVisited (chainLevel R₀ v.chain j) u) ∧
          ¬ (chainRecord R₀ v.chain).erase.NDom u ∧
          ∀ j ≤ v.chain.length, w = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * j))).visited u) := by
  intro v hv q' hq'
  obtain ⟨_, _, _, hchain, _⟩ := runPackets_sound hR hb hi hρ hD o ho ov hov pks hstages
  obtain ⟨hr, hc, _, _⟩ := (runPackets (Handoff.initial R₀ D o ov) pks).views_spec v hv
  have hle : v.index ≤ (runPackets (Handoff.initial R₀ D o ov) pks).advances :=
    ((runPackets (Handoff.initial R₀ D o ov) pks).reached_isSome v.index).mp (by rw [hr]; rfl)
  have hcr : ChainRealises σ₀ i R₀ v.chain := by
    rw [hc]
    exact hchain v.index hle
  exact chainUnderlyingEvents_timestamps hb v.chain i R₀ o ov hcr.1 ho hov _ _
    (chainUnderlyingEvents_agrees_self R₀ o ov v.chain _ _ (stageRun_footprint_agrees_self _ _ _ _ v.packet)) q' hq'

/-- **Every question of the composed account** lies in the segment of one executed stage, whose chain has that
stage's index as length, and carries the reconciliation of `runPackets_segment_timestamps` through the levels it
traversed. -/
theorem runPackets_account_timestamps (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runPackets (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    ∀ q', Event.query q' ∈ (runPackets (Handoff.initial R₀ D o ov) pks).account →
      ∃ v ∈ (runPackets (Handoff.initial R₀ D o ov) pks).views,
        Event.query q' ∈ chainStageSegment R₀ o ov v.chain v.start.presentation v.packet ∧ v.chain.length = v.index ∧
        ((∃ x r, q' = .rotor x r ∧ (∀ j ≤ v.chain.length, ¬ (chainLevel R₀ v.chain j).Material x) ∧
            ∀ j ≤ v.chain.length, r = rotorOf (lapIter (i + 2 * j) σ₀ x)) ∨
          (∃ u w, q' = .vis u w ∧
            (∀ j < v.chain.length, ¬ (chainLevel R₀ v.chain j).erase.NDom u ∧
              ¬ ForcedVisited (chainLevel R₀ v.chain j) u) ∧
            ¬ (chainRecord R₀ v.chain).erase.NDom u ∧
            ∀ j ≤ v.chain.length, w = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * j))).visited u)) := by
  intro q' hq'
  rw [(runPackets (Handoff.initial R₀ D o ov) pks).account_eq_flatten_segments] at hq'
  obtain ⟨seg, hseg, hmem⟩ := List.mem_flatten.mp hq'
  unfold PacketTrace.segments at hseg
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hseg
  exact ⟨v, hv, hmem, (runPackets (Handoff.initial R₀ D o ov) pks).view_chain_length v hv,
    runPackets_segment_timestamps hR hb hi hρ hD o ho ov hov pks hstages v hv q' hmem⟩

/-- **A later failed stage does not invalidate an earlier successful prefix.** With the soundness premises only at the
hand-offs the run on the PREFIX `l₁` reaches, every such hand-off is reached by the run on `l₁ ++ l₂`, at the same
position, and is at its return — whatever the later packets `l₂` are and whatever happens to them (a later
shape failure, pipeline stop or non-assembled completion included). -/
theorem runPackets_sound_prefix (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (l₁ l₂ : List InputPacket)
    (hstages : ∀ k (hk : k < l₁.length) (h : Handoff), (runPackets (Handoff.initial R₀ D o ov) l₁).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (l₁[k]'hk)) :
    ∀ k (h : Handoff), (runPackets (Handoff.initial R₀ D o ov) l₁).reached k = some h →
      (runPackets (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).reached k = some h ∧ HandoffAtReturn σ₀ hb (i + 2 * k) h :=
  fun k h he => ⟨runPackets_reached_prefix l₁ l₂ _ k h he,
    (runPackets_sound hR hb hi hρ hD o ho ov hov l₁ hstages).1 k h he⟩

end Main

end TurmiteLean.Parity
