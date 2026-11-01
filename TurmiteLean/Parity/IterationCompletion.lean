import TurmiteLean.Parity.IterationSoundness

/-!
# Conditional completion of a finite packet-driven iteration: sufficient conditions at every reached hand-off

Kept separate from successful-output soundness (`IterationSoundness.lean`). The sufficient conditions of a stage
are stated at the hand-off actually reached and at its own absolute index; they mention no gate, no completion and
no realisation of the stage's output.

* **The per-stage sufficient conditions** (`StageCompleteAt σ₀ hb j h pk`), for a stage starting at the absolute
  index j at the reached hand-off h: STRUCTURAL — the packet is canonical at h (`PacketCanonical`: every list has
  the length of the domain generated for it at h; no semantic content); and, for the inputs the packet encodes there,
  ADEQUATE PERIOD BUDGETS — node (5) for the T_{j+2} periods of the generated site list, node (7) for the T_j
  periods of the generated parity-tracing contexts, node (9) for the T_{j+3} periods of the generated fossil sites,
  node (11) for the T_j periods of the generated node-(11) contexts — and SCHEDULE-SCOPED VECTOR CORRECTNESS —
  `CompCorrect` of the stage's own node-(7) and node-(11) vectors on their own generated schedules at index j.
  The stronger conditions imply the soundness premises (`stageSound_of_complete`).
* **One stage** (`stageRun_handed_of_budgets`, `Handoff.next_of_complete`): under the base hypotheses at T_j and
  these conditions the stage hands on — through the reviewed `foldSites_complete_of_budgets`,
  `node9_closed_of_budgets` and `assemble_actual` — the reviewed hand-off of its assembled payload, whose record
  realises T_{j+2}.
* **n stages** (`runPackets_complete_reached`, `runPackets_complete`): with the conditions required at every hand-off
  the run REACHES (the k-th at index i + 2k; conditional on reaching, so no completion is assumed), a list of n
  packets gives n successful advances, n attempts, nothing unconsumed, and a final record realising T_{i+2n}, at the
  terminal of the produced chain, with the whole chain realising its returns. **n = 0** (`runPackets_complete_nil`):
  the original record at T_i, zero advances.

Not claimed: automatic generation of budgets or vectors; correctness of arbitrary packet values; the existence of a
uniformly bounded packet supply; execution on any trajectory; any packet population; infinite iteration;
autonomous stored-state evolution; a fixed finite state space; bounded memory; residual elimination; eventual
highway behaviour; joint caches or vectors; executable extraction; Addendum 4.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The per-stage sufficient conditions -/

/-- **Sufficient conditions for a stage starting at the absolute index j at the reached hand-off h**: the packet is
canonical at h; for the inputs it encodes there, adequate period budgets — node (5) at T_{j+2}, node (7) at T_j,
node (9) at T_{j+3}, node (11) at T_j — and `CompCorrect` of the node-(7) and node-(11) vectors on their own
schedules at index j. No gate, no completion, no realisation of the output. -/
def StageCompleteAt (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) (pk : InputPacket) : Prop :=
  PacketCanonical h.state h.presentation h.rotor h.vis pk ∧
    ∀ s : StageInputs h.state h.presentation h.rotor h.vis, pk = s.toPacket →
      (∀ (k : Nat) (hk : k < (siteListOf h.state h.presentation).length),
        ∃ L : CurvePeriod (tiling (lapIter (j + 2) σ₀))
          ⟨((siteListOf h.state h.presentation)[k]'hk).1, ((siteListOf h.state h.presentation)[k]'hk).2⟩,
          L.length ≤ s.b ⟨k, hk⟩) ∧
      (∀ x ∈ s.items7, ∃ L : CurvePeriod (tiling (lapIter j σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2) ∧
      (∀ (k : Nat) (hk : k < s.sites9.length),
        ∃ L : CurvePeriod (tiling (lapIter (j + 3) σ₀)) ⟨(s.sites9[k]'hk).1, (s.sites9[k]'hk).2⟩, L.length ≤ s.b9 ⟨k, hk⟩) ∧
      (∀ x ∈ s.items11, ∃ L : CurvePeriod (tiling (lapIter j σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2) ∧
      CompCorrect σ₀ hb j s.schedule7 s.w ∧ CompCorrect σ₀ hb j s.schedule11 s.w11

/-- The sufficient conditions are stronger than the soundness premises. -/
theorem stageSound_of_complete {σ₀ : SymbolField} {hb : BlockAligned σ₀} {j : Nat} {h : Handoff} {pk : InputPacket}
    (hc : StageCompleteAt σ₀ hb j h pk) : StageSoundAt σ₀ hb j h pk :=
  fun s hs => ⟨((hc.2 s hs).2.1), (hc.2 s hs).2.2.2.2.1, (hc.2 s hs).2.2.2.2.2⟩

/-! ## One stage -/

section OneStage
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **One stage hands on under the sufficient conditions**: at a record realising T_i, with the packet canonical,
adequate period budgets for nodes (5), (7), (9) and (11) and the schedule-scoped `CompCorrect` premises, the stage
completes and hands on the reviewed hand-off of its assembled payload, whose record realises T_{i+2} — through the
reviewed `foldSites_complete_of_budgets`, `node9_closed_of_budgets` and `assemble_actual`; nothing about the gates
or the output is assumed. -/
theorem stageRun_handed_of_budgets (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (pk : InputPacket) (hshape : PacketCanonical R D o ov pk)
    (hbud5 : ∀ s : StageInputs R D o ov, pk = s.toPacket → ∀ (k : Nat) (hk : k < (siteListOf R D).length),
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) ⟨((siteListOf R D)[k]'hk).1, ((siteListOf R D)[k]'hk).2⟩,
        L.length ≤ s.b ⟨k, hk⟩)
    (hbudget : ∀ s : StageInputs R D o ov, pk = s.toPacket →
      ∀ x ∈ s.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hbud9 : ∀ s : StageInputs R D o ov, pk = s.toPacket → ∀ (k : Nat) (hk : k < s.sites9.length),
      ∃ L : CurvePeriod (tiling (lapIter (i + 3) σ₀)) ⟨(s.sites9[k]'hk).1, (s.sites9[k]'hk).2⟩, L.length ≤ s.b9 ⟨k, hk⟩)
    (hbudget11 : ∀ s : StageInputs R D o ov, pk = s.toPacket →
      ∀ x ∈ s.items11, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hw : ∀ s : StageInputs R D o ov, pk = s.toPacket → CompCorrect σ₀ hb i s.schedule7 s.w)
    (hw11 : ∀ s : StageInputs R D o ov, pk = s.toPacket → CompCorrect σ₀ hb i s.schedule11 s.w11) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      (stageRun R D o ov pk).handoffResult o ov = some (handoff R D P hok o ov) ∧
        RealisesArcs (handoff R D P hok o ov).state σ₀ (i + 2) := by
  obtain ⟨s₁, hpk1⟩ := hshape
  have hall : AllClosed (foldSites R o (siteListOf R D) s₁.b) :=
    foldSites_complete_of_budgets hR hb hD o ho s₁.b (hbud5 s₁ hpk1)
  have hall9 : AllClosed s₁.run9.receipts :=
    node9_closed_of_budgets hR hb hi hρ hD o ho ov hov s₁.b hall s₁.b7 s₁.w (hw s₁ hpk1) (hbudget s₁ hpk1) s₁.b9
      (hbud9 s₁ hpk1)
  obtain ⟨P, hok, _, hasm, hreal⟩ := assemble_actual hR hb hi hρ hD o ho ov hov s₁.b hall s₁.b7 s₁.w (hw s₁ hpk1)
    (hbudget s₁ hpk1) s₁.b9 hall9 s₁.b11 s₁.w11 (hw11 s₁ hpk1) (hbudget11 s₁ hpk1)
  have hasm' : s₁.assembled = .assembled s₁.run P hok := hasm
  have hrun1 : stageRun R D o ov pk = s₁.outcome := by
    rw [hpk1]
    exact stageRun_toPacket s₁
  have hH : (stageRun R D o ov pk).handoffResult o ov = some (handoff R D P hok o ov) := by
    rw [hrun1, s₁.outcome_handoffResult]
    unfold StageInputs.handoffOutput
    rw [hasm']
    rfl
  exact ⟨P, hok, hH, hreal⟩

end OneStage

section AtReturn
variable {σ₀ : SymbolField} (hb : BlockAligned σ₀)

/-- **One advance under the sufficient conditions**: a stage at a hand-off at T_j whose conditions hold hands on,
and the produced hand-off is at T_{j+2}. -/
theorem Handoff.next_of_complete (hρ : ReflInvariant σ₀) {j : Nat} {h : Handoff} {pk : InputPacket}
    (hh : HandoffAtReturn σ₀ hb j h) (hc : StageCompleteAt σ₀ hb j h pk) :
    ∃ h', h.next pk = some h' ∧ HandoffAtReturn σ₀ hb (j + 2) h' := by
  obtain ⟨hR, hi, hD, ho, hov⟩ := hh
  obtain ⟨P, hok, hH, _⟩ := stageRun_handed_of_budgets hR hb hi hρ hD h.rotor ho h.vis hov pk hc.1
    (fun s hs => (hc.2 s hs).1) (fun s hs => (hc.2 s hs).2.1) (fun s hs => (hc.2 s hs).2.2.1)
    (fun s hs => (hc.2 s hs).2.2.2.1) (fun s hs => (hc.2 s hs).2.2.2.2.1) (fun s hs => (hc.2 s hs).2.2.2.2.2)
  exact ⟨_, hH, (Handoff.next_atReturn hb hρ ⟨hR, hi, hD, ho, hov⟩ (stageSound_of_complete hc) hH).1⟩

end AtReturn

/-! ## n stages -/

/-- **Completion at every reached hand-off.** From a hand-off at T_j, with the sufficient conditions at every hand-off
the run reaches (the k-th at index j + 2k), the run does not stop, advances once per packet, and its final hand-off
is at T_{j+2n}. -/
theorem runPackets_complete_reached {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) :
    ∀ (pks : List InputPacket) (h : Handoff) (j : Nat), HandoffAtReturn σ₀ hb j h →
      (∀ k (hk : k < pks.length) (h' : Handoff), (runPackets h pks).reached k = some h' →
        StageCompleteAt σ₀ hb (j + 2 * k) h' (pks[k]'hk)) →
      (runPackets h pks).stopped = false ∧ (runPackets h pks).advances = pks.length ∧
        HandoffAtReturn σ₀ hb (j + 2 * pks.length) (runPackets h pks).final := by
  intro pks
  induction pks with
  | nil =>
    intro h j hh _
    rw [runPackets_nil]
    have e : j + 2 * ([] : List InputPacket).length = j := by simp
    rw [e]
    exact ⟨rfl, rfl, hh⟩
  | cons pk rest ih =>
    intro h j hh hcond
    have hc0 : StageCompleteAt σ₀ hb j h pk := by
      have := hcond 0 (by simp) h ((runPackets h (pk :: rest)).reached_zero)
      have e : j + 2 * 0 = j := by omega
      rw [e] at this
      exact this
    obtain ⟨h₁, hn, hh₁⟩ := Handoff.next_of_complete hb hρ hh hc0
    rw [runPackets_cons_some h pk rest h₁ hn] at hcond ⊢
    have hcond' : ∀ k (hk : k < rest.length) (h' : Handoff), (runPackets h₁ rest).reached k = some h' →
        StageCompleteAt σ₀ hb (j + 2 + 2 * k) h' (rest[k]'hk) := by
      intro k hk h' he
      have := hcond (k + 1) (by simp; omega) h' he
      have e : j + 2 * (k + 1) = j + 2 + 2 * k := by omega
      rw [e] at this
      exact this
    obtain ⟨hst, hadv, hfin⟩ := ih h₁ (j + 2) hh₁ hcond'
    have e : j + 2 * (pk :: rest).length = j + 2 + 2 * rest.length := by simp; omega
    rw [e]
    exact ⟨hst, congrArg (· + 1) hadv, hfin⟩

section Main
variable {R₀ : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Conditional completion of n stages.** From `RealisesArcs R₀ σ₀ i`, `BlockAligned σ₀`, odd i,
`ReflInvariant σ₀`, `PresentsOld R₀ D` and correct original restricted oracles, with the sufficient conditions
`StageCompleteAt` required at every hand-off the run reaches (the k-th at index i + 2k): a list of n packets gives
n successful advances and n attempts, nothing unconsumed, a final record at the terminal of the produced chain
realising T_{i+2n} with its presentation and oracles correct there, and the whole produced chain realising its
returns. The conditions assume no completion, no gate and no realisation of any output. -/
theorem runPackets_complete (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runPackets (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    (runPackets (Handoff.initial R₀ D o ov) pks).stopped = false ∧
      (runPackets (Handoff.initial R₀ D o ov) pks).advances = pks.length ∧
      (runPackets (Handoff.initial R₀ D o ov) pks).attempted = pks.length ∧
      (runPackets (Handoff.initial R₀ D o ov) pks).unconsumed = [] ∧
      (runPackets (Handoff.initial R₀ D o ov) pks).records.length = pks.length ∧
      RealisesArcs (runPackets (Handoff.initial R₀ D o ov) pks).final.state σ₀ (i + 2 * pks.length) ∧
      HandoffAtReturn σ₀ hb (i + 2 * pks.length) (runPackets (Handoff.initial R₀ D o ov) pks).final ∧
      (runPackets (Handoff.initial R₀ D o ov) pks).final.state =
        chainRecord R₀ (runPackets (Handoff.initial R₀ D o ov) pks).records ∧
      ChainRealises σ₀ i R₀ (runPackets (Handoff.initial R₀ D o ov) pks).records := by
  obtain ⟨hst, hadv, hfin⟩ := runPackets_complete_reached hb hρ pks (Handoff.initial R₀ D o ov) i
    (handoffAtReturn_initial hb hR hi hD o ho ov hov) hcond
  obtain ⟨_, hatt, hun⟩ := runPackets_not_stopped pks (Handoff.initial R₀ D o ov) hst
  obtain ⟨_, _, hchain⟩ := runPackets_final_sound hR hb hi hρ hD o ho ov hov pks
    (fun k hk h he => stageSound_of_complete (hcond k hk h he))
  refine ⟨hst, hadv, hatt, hun, ?_, hfin.1, hfin, (runPackets (Handoff.initial R₀ D o ov) pks).final_state_chain, hchain⟩
  rw [PacketTrace.records_length, hadv]

/-- **n = 0**: the empty packet list completes trivially — zero advances, the original record realising T_i at the
terminal of the empty chain. -/
theorem runPackets_complete_nil (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R₀ o)
    (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) :
    (runPackets (Handoff.initial R₀ D o ov) []).stopped = false ∧
      (runPackets (Handoff.initial R₀ D o ov) []).advances = 0 ∧
      (runPackets (Handoff.initial R₀ D o ov) []).final = Handoff.initial R₀ D o ov ∧
      RealisesArcs (runPackets (Handoff.initial R₀ D o ov) []).final.state σ₀ (i + 2 * 0) ∧
      HandoffAtReturn σ₀ hb (i + 2 * 0) (runPackets (Handoff.initial R₀ D o ov) []).final ∧
      ChainRealises σ₀ i R₀ (runPackets (Handoff.initial R₀ D o ov) []).records := by
  rw [runPackets_nil]
  have e : i + 2 * 0 = i := by omega
  rw [e]
  exact ⟨rfl, rfl, rfl, hR, handoffAtReturn_initial hb hR hi hD o ho ov hov, trivial, hR⟩

/-- **Every stage of a completed run realises its own index + 2**: under the sufficient conditions, the k-th
produced hand-off (0-indexed) is at T_{i+2(k+1)} — the record assembled by the stage starting at index i + 2k. -/
theorem runPackets_complete_stages (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runPackets (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    ∀ k (hk : k < (runPackets (Handoff.initial R₀ D o ov) pks).handoffs.length),
      HandoffAtReturn σ₀ hb (i + 2 * k + 2) ((runPackets (Handoff.initial R₀ D o ov) pks).handoffs[k]) := by
  intro k hk
  have := (runPackets_sound hR hb hi hρ hD o ho ov hov pks
    (fun k hk h he => stageSound_of_complete (hcond k hk h he))).2.1 k hk
  have e : i + 2 * (k + 1) = i + 2 * k + 2 := by omega
  rw [e] at this
  exact this

end Main

end TurmiteLean.Parity
