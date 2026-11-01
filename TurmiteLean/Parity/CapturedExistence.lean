import TurmiteLean.Parity.PacketExistence

/-!
# Existence of sufficient packet lists for every finite horizon of the captured iteration

A MATHEMATICAL EXISTENCE PROOF by finite induction on the horizon, over the reviewed captured runner `runCaptured`
and the reviewed, UNCHANGED `StageCompleteAt`; the packets are the sufficient packets of `PacketExistence.lean`
(classical choice per position and the actual crossing history), so nothing here is an algorithm on the stored
state and the permitted queries.

* **The reached-indexed induction** (`exists_packets_complete_reached`): from ANY authentic hand-off h at an
  absolute return j (`HandoffAtReturn σ₀ hb j h`, with `ReflInvariant σ₀`), for every n there is a list of n packets
  whose captured run satisfies `StageCompleteAt` at every hand-off it reaches (the k-th at index j + 2k), never
  stops, advances n times and ends at a hand-off at T_{j+2n}; its k-th packet is the sufficient packet of the
  hand-off the run actually reached after k advances. Each induction step selects the next packet for the hand-off
  ACTUALLY PRODUCED by the preceding stage — its record, presentation and nested adapters retained — after deriving,
  through the reviewed `Handoff.next_of_complete`, that this hand-off is at T_{j+2}. No future completion, future
  realisation, packet supply or conclusion is assumed.
* **Every finite horizon from the initial hypotheses** (`exists_packets_complete`): from `RealisesArcs R₀ σ₀ i`,
  `BlockAligned σ₀`, odd i, `ReflInvariant σ₀`, `PresentsOld R₀ D` and correct restricted rotor and visitedness
  oracles at T_i, for every n a list of n packets on which the captured runner completes all n stages: no stop,
  nothing unconsumed, exactly n attempts, advances, receipts and produced records, `StageCompleteAt` at every reached
  stage with index i + 2k, every produced hand-off at its absolute return, the final record realising T_{i+2n} with
  `HandoffAtReturn` there, and `ChainRealises` for the produced record chain — the premises of the reviewed
  `runCaptured_complete`, `runCaptured_complete_stages` and `runCaptured_complete_receipts` derived, not assumed.
  Every stored outcome is completed and assembled (`exists_packets_complete_receipts`); n = 0 is witnessed by the
  empty list (`exists_packets_complete_nil`).
* **Continuation** (`exists_packets_continue`, `exists_packets_continue_initial`): any authentic final hand-off of a
  captured prefix that did not stop admits any finite number m of further stages; the longer run is the prefix's
  captured trace with the continuation grafted at its leaf (the reviewed `runCaptured_append_of_complete`), the
  prefix's stored receipts come first and unchanged, and the final hand-off is at the absolute return m stages on.
  The initial form derives the prefix's authenticity from the reviewed `runCaptured_complete` and proves the reviewed
  completion premise for the whole concatenated list (through `CapturedTrace.graft_reached_add`).

σ₀ and the absolute return indices are kept throughout: no crossing or visitedness history is restarted at an
intermediate hand-off. Not claimed: a computable packet generator; budgets or vectors derived from the stored state
and the permitted queries; a uniform budget or a bound determined by stored material; residual elimination;
autonomous closure; infinite iteration; eventual periodicity; a highway theorem; joint caches or vectors;
executable extraction; Addendum 4.
-/

namespace TurmiteLean.Parity

/-! ## Positions past a grafted prefix -/

/-- **Past the prefix, a graft is its continuation**: after a prefix that did not stop, the hand-off the grafted trace
reaches after `t.advances + k` advances is the one the continuation reaches after k. -/
theorem CapturedTrace.graft_reached_add : ∀ {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final) (k : Nat),
    t.stopped = false → (t.graft t').reached (t.advances + k) = t'.reached k
  | _, .nil _, t', k, _ => by
    show t'.reached (0 + k) = t'.reached k
    rw [Nat.zero_add]
  | _, .stop _ _ _ _ _ _, _, _, hst => by cases hst
  | _, .step h₀ pk out hout h₁ hs t, t', k, hst => by
    have e : t.advances + 1 + k = (t.advances + k) + 1 := Nat.add_right_comm _ _ _
    show (CapturedTrace.step h₀ pk out hout h₁ hs (t.graft t')).reached (t.advances + 1 + k) = t'.reached k
    rw [e]
    exact t.graft_reached_add t' k hst

/-! ## The reached-indexed induction -/

/-- **Finite packet existence from any authentic hand-off.** From a hand-off at T_j (`HandoffAtReturn σ₀ hb j h`) of a
block-aligned, reflection-invariant start, for every n there is a list of n packets such that: `StageCompleteAt` holds
at every hand-off the captured run reaches (the k-th at the absolute index j + 2k); the k-th packet is the sufficient
packet of the k-th reached hand-off; the run does not stop, advances n times, and its final hand-off is at T_{j+2n}.
By induction on n, generalising the hand-off and the index: each step selects the sufficient packet of the CURRENT
hand-off, derives through `Handoff.next_of_complete` that the hand-off the reviewed stage produces is at T_{j+2}, and
continues from that produced hand-off. -/
theorem exists_packets_complete_reached {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) :
    ∀ (n : Nat) (h : Handoff) (j : Nat), HandoffAtReturn σ₀ hb j h →
      ∃ pks : List InputPacket, pks.length = n ∧
        (∀ k (hk : k < pks.length) (h' : Handoff), (runCaptured h pks).reached k = some h' →
          StageCompleteAt σ₀ hb (j + 2 * k) h' (pks[k]'hk)) ∧
        (∀ k (hk : k < pks.length) (h' : Handoff), (runCaptured h pks).reached k = some h' →
          pks[k]'hk = sufficientPacket σ₀ hb (j + 2 * k) h') ∧
        (runCaptured h pks).stopped = false ∧ (runCaptured h pks).advances = n ∧
        HandoffAtReturn σ₀ hb (j + 2 * n) (runCaptured h pks).final := by
  intro n
  induction n with
  | zero =>
    intro h j hh
    have e0 : j + 2 * 0 = j := by omega
    refine ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (Nat.not_lt_zero k), ?_, ?_, ?_⟩
    · rw [runCaptured_nil]
      rfl
    · rw [runCaptured_nil]
      rfl
    · rw [runCaptured_nil, e0]
      exact hh
  | succ n ih =>
    intro h j hh
    obtain ⟨h₁, hn, hh₁⟩ := Handoff.next_of_complete hb hρ hh (sufficientPacket_complete σ₀ hb j h)
    obtain ⟨rest, hlen, hcond, hsel, hst, hadv, hfin⟩ := ih h₁ (j + 2) hh₁
    have hrun := runCaptured_cons_some h (sufficientPacket σ₀ hb j h) rest h₁ hn
    refine ⟨sufficientPacket σ₀ hb j h :: rest, by rw [List.length_cons, hlen], ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk h' he
      rw [hrun] at he
      cases k with
      | zero =>
        have e : h = h' := Option.some.inj he
        have e0 : j + 2 * 0 = j := by omega
        rw [← e, e0]
        exact sufficientPacket_complete σ₀ hb j h
      | succ k =>
        have hk' : k < rest.length := by
          rw [List.length_cons] at hk
          omega
        have hc := hcond k hk' h' he
        have e1 : j + 2 + 2 * k = j + 2 * (k + 1) := by omega
        rw [e1] at hc
        exact hc
    · intro k hk h' he
      rw [hrun] at he
      cases k with
      | zero =>
        have e : h = h' := Option.some.inj he
        have e0 : j + 2 * 0 = j := by omega
        show sufficientPacket σ₀ hb j h = sufficientPacket σ₀ hb (j + 2 * 0) h'
        rw [← e, e0]
      | succ k =>
        have hk' : k < rest.length := by
          rw [List.length_cons] at hk
          omega
        have hs := hsel k hk' h' he
        have e1 : j + 2 + 2 * k = j + 2 * (k + 1) := by omega
        rw [e1] at hs
        exact hs
    · rw [hrun]
      exact hst
    · rw [hrun]
      show (runCaptured h₁ rest).advances + 1 = n + 1
      rw [hadv]
    · rw [hrun]
      have e2 : j + 2 + 2 * n = j + 2 * (n + 1) := by omega
      rw [e2] at hfin
      exact hfin

/-! ## Every finite horizon from the initial hypotheses -/

section Main
variable {R₀ : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Finite packet existence for every horizon.** From `RealisesArcs R₀ σ₀ i`, `BlockAligned σ₀`, odd i,
`ReflInvariant σ₀`, `PresentsOld R₀ D` and correct restricted rotor and visitedness oracles at T_i: for every n there
is a list of n packets on which the captured runner completes all n stages — `StageCompleteAt` at every reached
stage (index i + 2k), each packet the sufficient packet of the hand-off actually reached, no stop, nothing
unconsumed, exactly n attempts, advances, receipts and produced records, every produced hand-off at its absolute
return, the final record realising T_{i+2n} at the terminal of the produced chain with `HandoffAtReturn` there, and
`ChainRealises` for the produced chain. The completion premise is derived (`exists_packets_complete_reached` at
`handoffAtReturn_initial`); the conclusions come from the reviewed `runCaptured_complete`,
`runCaptured_complete_receipts` and `runCaptured_complete_stages`. -/
theorem exists_packets_complete (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (n : Nat) :
    ∃ pks : List InputPacket, pks.length = n ∧
      (∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
        StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) ∧
      (∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
        pks[k]'hk = sufficientPacket σ₀ hb (i + 2 * k) h) ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).stopped = false ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).unconsumed = [] ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).attempted = n ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).advances = n ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).receipts.length = n ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).records.length = n ∧
      (∀ k (hk : k < (runCaptured (Handoff.initial R₀ D o ov) pks).handoffs.length),
        HandoffAtReturn σ₀ hb (i + 2 * k + 2) ((runCaptured (Handoff.initial R₀ D o ov) pks).handoffs[k])) ∧
      RealisesArcs (runCaptured (Handoff.initial R₀ D o ov) pks).final.state σ₀ (i + 2 * n) ∧
      HandoffAtReturn σ₀ hb (i + 2 * n) (runCaptured (Handoff.initial R₀ D o ov) pks).final ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).final.state =
        chainRecord R₀ (runCaptured (Handoff.initial R₀ D o ov) pks).records ∧
      ChainRealises σ₀ i R₀ (runCaptured (Handoff.initial R₀ D o ov) pks).records := by
  obtain ⟨pks, hlen, hcond, hsel, -, -, -⟩ := exists_packets_complete_reached hb hρ n (Handoff.initial R₀ D o ov) i
    (handoffAtReturn_initial hb hR hi hD o ho ov hov)
  obtain ⟨hst, hadv, hatt, hun, hrec, hreal, hfin, hstate, hchain⟩ :=
    runCaptured_complete hR hb hi hρ hD o ho ov hov pks hcond
  obtain ⟨hrcpt, -⟩ := runCaptured_complete_receipts hR hb hi hρ hD o ho ov hov pks hcond
  have hstages := runCaptured_complete_stages hR hb hi hρ hD o ho ov hov pks hcond
  subst hlen
  exact ⟨pks, rfl, hcond, hsel, hst, hun, hatt, hadv, hrcpt, hrec, hstages, hreal, hfin, hstate, hchain⟩

/-- **Every stored outcome is a completed and assembled stage**, one per packet, on a list of n packets satisfying the
completion premise at every reached hand-off (through the reviewed `runCaptured_complete_receipts`). -/
theorem exists_packets_complete_receipts (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (n : Nat) :
    ∃ pks : List InputPacket, pks.length = n ∧
      (∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
        StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).receipts.length = n ∧
      ∀ r ∈ (runCaptured (Handoff.initial R₀ D o ov) pks).receipts,
        ∃ (s : StageInputs r.start.state r.start.presentation r.start.rotor r.start.vis) (c : Capture11)
          (res src : Node11Result) (P : TargetPayload)
          (hok : targetAvailable r.start.state r.start.presentation P = true),
          r.outcome = .completed s c res (.assembled src P hok) := by
  obtain ⟨pks, hlen, hcond, -, -, -, -⟩ := exists_packets_complete_reached hb hρ n (Handoff.initial R₀ D o ov) i
    (handoffAtReturn_initial hb hR hi hD o ho ov hov)
  obtain ⟨hrcpt, hall⟩ := runCaptured_complete_receipts hR hb hi hρ hD o ho ov hov pks hcond
  subst hlen
  exact ⟨pks, rfl, hcond, hrcpt, hall⟩

/-- **n = 0**: the only list of length 0 is the empty list, which satisfies the completion premise vacuously; the
captured run on it stops nowhere, attempts and advances nothing, stores no receipt, and ends at the original
hand-off at T_i (through the reviewed `runCaptured_complete_nil`; `ReflInvariant` is not needed). -/
theorem exists_packets_complete_nil (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R₀ o)
    (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) :
    (∀ pks : List InputPacket, pks.length = 0 → pks = []) ∧
      (∀ k (hk : k < ([] : List InputPacket).length) (h : Handoff),
        (runCaptured (Handoff.initial R₀ D o ov) []).reached k = some h →
          StageCompleteAt σ₀ hb (i + 2 * k) h (([] : List InputPacket)[k]'hk)) ∧
      (runCaptured (Handoff.initial R₀ D o ov) []).stopped = false ∧
      (runCaptured (Handoff.initial R₀ D o ov) []).unconsumed = [] ∧
      (runCaptured (Handoff.initial R₀ D o ov) []).attempted = 0 ∧
      (runCaptured (Handoff.initial R₀ D o ov) []).advances = 0 ∧
      (runCaptured (Handoff.initial R₀ D o ov) []).receipts = [] ∧
      (runCaptured (Handoff.initial R₀ D o ov) []).records = [] ∧
      (runCaptured (Handoff.initial R₀ D o ov) []).final = Handoff.initial R₀ D o ov ∧
      RealisesArcs (runCaptured (Handoff.initial R₀ D o ov) []).final.state σ₀ (i + 2 * 0) ∧
      HandoffAtReturn σ₀ hb (i + 2 * 0) (runCaptured (Handoff.initial R₀ D o ov) []).final ∧
      ChainRealises σ₀ i R₀ (runCaptured (Handoff.initial R₀ D o ov) []).records := by
  obtain ⟨hst, hadv, hfin, hreal, hat, hchain⟩ := runCaptured_complete_nil hR hb hi hD o ho ov hov
  obtain ⟨-, hatt, -, hun, -, -, hrc, -⟩ := runCaptured_nil_spec (Handoff.initial R₀ D o ov)
  refine ⟨fun pks h0 => List.length_eq_zero_iff.mp h0, fun k hk => absurd hk (Nat.not_lt_zero k), hst, hun, hatt,
    hadv, hrc, ?_, hfin, hreal, hat, hchain⟩
  rw [runCaptured_nil]
  rfl

end Main

/-! ## Continuation after a completed captured prefix -/

/-- **Any authentic final hand-off of a captured prefix that did not stop admits any finite number of further
stages.** For every m there is a list l₂ of m packets satisfying `StageCompleteAt` at every hand-off its captured run
from the prefix's final hand-off reaches (the k-th at j' + 2k, its packets the sufficient packets of those hand-offs);
the captured run on `l₁ ++ l₂` is the prefix's captured trace with that continuation grafted at its leaf; the
prefix's stored receipts come first and unchanged, followed by the continuation's; it does not stop, leaves nothing
unconsumed, adds m attempts, m advances and the continuation's records, and ends at a hand-off at T_{j'+2m}. -/
theorem exists_packets_continue {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (h : Handoff)
    (l₁ : List InputPacket) (j' : Nat) (hst : (runCaptured h l₁).stopped = false)
    (hfin : HandoffAtReturn σ₀ hb j' (runCaptured h l₁).final) (m : Nat) :
    ∃ l₂ : List InputPacket, l₂.length = m ∧
      (∀ k (hk : k < l₂.length) (h' : Handoff), (runCaptured (runCaptured h l₁).final l₂).reached k = some h' →
        StageCompleteAt σ₀ hb (j' + 2 * k) h' (l₂[k]'hk)) ∧
      (∀ k (hk : k < l₂.length) (h' : Handoff), (runCaptured (runCaptured h l₁).final l₂).reached k = some h' →
        l₂[k]'hk = sufficientPacket σ₀ hb (j' + 2 * k) h') ∧
      runCaptured h (l₁ ++ l₂) = (runCaptured h l₁).graft (runCaptured (runCaptured h l₁).final l₂) ∧
      (runCaptured h (l₁ ++ l₂)).receipts =
        (runCaptured h l₁).receipts ++ (runCaptured (runCaptured h l₁).final l₂).receipts ∧
      (runCaptured h (l₁ ++ l₂)).stopped = false ∧
      (runCaptured h (l₁ ++ l₂)).unconsumed = [] ∧
      (runCaptured h (l₁ ++ l₂)).attempted = (runCaptured h l₁).attempted + m ∧
      (runCaptured h (l₁ ++ l₂)).advances = (runCaptured h l₁).advances + m ∧
      (runCaptured h (l₁ ++ l₂)).records =
        (runCaptured h l₁).records ++ (runCaptured (runCaptured h l₁).final l₂).records ∧
      HandoffAtReturn σ₀ hb (j' + 2 * m) (runCaptured h (l₁ ++ l₂)).final := by
  obtain ⟨l₂, hlen, hcond, hsel, hst₂, hadv₂, hfin₂⟩ := exists_packets_complete_reached hb hρ m _ j' hfin
  obtain ⟨-, hatt₂, hun₂⟩ := runCaptured_not_stopped l₂ (runCaptured h l₁).final hst₂
  have hgraft := runCaptured_append_of_complete l₁ l₂ h hst
  refine ⟨l₂, hlen, hcond, hsel, hgraft, runCaptured_append_receipts l₁ l₂ h hst, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgraft, CapturedTrace.graft_stopped _ _ hst]
    exact hst₂
  · rw [hgraft, CapturedTrace.graft_unconsumed _ _ hst]
    exact hun₂
  · rw [hgraft, CapturedTrace.graft_attempted _ _ hst, hatt₂, hlen]
  · rw [hgraft, CapturedTrace.graft_advances _ _ hst, hadv₂]
  · rw [hgraft, CapturedTrace.graft_records _ _ hst]
  · rw [hgraft, CapturedTrace.graft_final _ _ hst]
    exact hfin₂

section Initial
variable {R₀ : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Continuation from the initial hand-off.** A prefix l₁ satisfying the completion premise at every hand-off its
captured run reaches has, by the reviewed `runCaptured_complete`, a final hand-off at T_{i+2·|l₁|} and does not stop;
for every m there is then a list l₂ of m packets such that the concatenated list `l₁ ++ l₂` satisfies the reviewed
completion premise at every hand-off ITS captured run reaches (index i + 2k), the longer run is the prefix's trace
with the continuation grafted at its leaf, the prefix's stored receipts come first and unchanged, and the longer run
completes all |l₁| + m stages, its final record realising T_{i+2(|l₁|+m)} and its whole produced chain realising its
returns. -/
theorem exists_packets_continue_initial (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (l₁ : List InputPacket)
    (hcond₁ : ∀ k (hk : k < l₁.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) l₁).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (l₁[k]'hk)) (m : Nat) :
    ∃ l₂ : List InputPacket, l₂.length = m ∧
      (∀ k (hk : k < (l₁ ++ l₂).length) (h : Handoff),
        (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).reached k = some h →
          StageCompleteAt σ₀ hb (i + 2 * k) h ((l₁ ++ l₂)[k]'hk)) ∧
      runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂) =
        (runCaptured (Handoff.initial R₀ D o ov) l₁).graft
          (runCaptured (runCaptured (Handoff.initial R₀ D o ov) l₁).final l₂) ∧
      (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).receipts =
        (runCaptured (Handoff.initial R₀ D o ov) l₁).receipts ++
          (runCaptured (runCaptured (Handoff.initial R₀ D o ov) l₁).final l₂).receipts ∧
      (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).stopped = false ∧
      (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).unconsumed = [] ∧
      (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).attempted = l₁.length + m ∧
      (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).advances = l₁.length + m ∧
      (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).records.length = l₁.length + m ∧
      RealisesArcs (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).final.state σ₀ (i + 2 * (l₁.length + m)) ∧
      HandoffAtReturn σ₀ hb (i + 2 * (l₁.length + m)) (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).final ∧
      (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).final.state =
        chainRecord R₀ (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).records ∧
      ChainRealises σ₀ i R₀ (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).records := by
  obtain ⟨hst₁, hadv₁, -, -, -, -, hfin₁, -, -⟩ := runCaptured_complete hR hb hi hρ hD o ho ov hov l₁ hcond₁
  obtain ⟨l₂, hlen, hcond₂, -, -, -, -⟩ := exists_packets_complete_reached hb hρ m _ (i + 2 * l₁.length) hfin₁
  have hgraft := runCaptured_append_of_complete l₁ l₂ (Handoff.initial R₀ D o ov) hst₁
  have hcond : ∀ k (hk : k < (l₁ ++ l₂).length) (h : Handoff),
      (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).reached k = some h →
        StageCompleteAt σ₀ hb (i + 2 * k) h ((l₁ ++ l₂)[k]'hk) := by
    intro k hk h he
    rw [hgraft] at he
    rcases Nat.lt_or_ge k l₁.length with hk1 | hk1
    · rw [CapturedTrace.graft_reached (runCaptured (Handoff.initial R₀ D o ov) l₁)
        (runCaptured (runCaptured (Handoff.initial R₀ D o ov) l₁).final l₂) k hst₁
        (by rw [hadv₁]; exact Nat.le_of_lt hk1)] at he
      rw [List.getElem_append_left hk1]
      exact hcond₁ k hk1 h he
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + l₁.length := ⟨k - l₁.length, by omega⟩
      have hk2 : k' < l₂.length := by
        rw [List.length_append] at hk
        omega
      have e := CapturedTrace.graft_reached_add (runCaptured (Handoff.initial R₀ D o ov) l₁)
        (runCaptured (runCaptured (Handoff.initial R₀ D o ov) l₁).final l₂) k' hst₁
      rw [hadv₁, Nat.add_comm l₁.length k'] at e
      rw [e] at he
      have hc := hcond₂ k' hk2 h he
      have e1 : i + 2 * l₁.length + 2 * k' = i + 2 * (k' + l₁.length) := by omega
      rw [e1] at hc
      rw [← List.getElem_append_right' l₁ hk2]
      exact hc
  obtain ⟨hst, hadv, hatt, hun, hrec, hreal, hfin, hstate, hchain⟩ :=
    runCaptured_complete hR hb hi hρ hD o ho ov hov (l₁ ++ l₂) hcond
  rw [List.length_append, hlen] at hadv hatt hrec hreal hfin
  exact ⟨l₂, hlen, hcond, hgraft, runCaptured_append_receipts l₁ l₂ _ hst₁, hst, hun, hatt, hadv, hrec, hreal, hfin,
    hstate, hchain⟩

end Initial

end TurmiteLean.Parity
