import TurmiteLean.Parity.SemanticAdequacy
import TurmiteLean.Parity.CapturedExistence

/-!
# The finite operational model has actual instances at every odd return, the blank trajectory included

Instantiation of the reviewed packet-existence theorem `exists_packets_complete` at the semantic hand-off of
`SemanticState.lean`, with every witness and premise derived: the record `observeArcs σ₀ i` realises T_i
(`observeArcs_realises`), its presentation is the classically chosen `semanticPresentation` (from the reviewed
`exists_presentation`), and the root oracles are the actual restricted oracles (correct by definition). The outputs
are then identified by `SemanticAdequacy.lean`.

* **Every odd return of a block-aligned, reflection-invariant start** (`semantic_finite_horizon`): the ONE FIXED
  hand-off `semanticHandoff σ₀ hb i` — its presentation and root oracles fixed before n is quantified — has the
  state `observeArcs σ₀ i`, is authentic at T_i, and for every n there is a list of n packets on which the captured
  runner completes all n stages: the unchanged `StageCompleteAt` at every reached hand-off (index i + 2k), no stop,
  nothing unconsumed, exactly n attempts, advances, receipts and produced records, the produced records exactly
  `observeArcs σ₀ (i + 2 * (k + 1))` for k < n, every produced hand-off at its absolute return, the final state
  exactly `observeArcs σ₀ (i + 2 * n)` realising T_{i+2n} with `HandoffAtReturn` there, the produced chain realising
  its returns, and the actual-history description `ActualAt` of every produced record and of the final state.
  `exists_semantic_finite_horizon` is the existential form, the hand-off quantified BEFORE n.
* **The blank trajectory from its first return** (`blank_finite_horizon`, and the named-hand-off form
  `blank_finite_horizon_semanticHandoff`): the same statement for σ₀ = `blank` and i = 1, with NO hypothesis — the
  caller supplies no realisation, presentation, oracle-correctness or per-stage premise; `blank_blockAligned`,
  `blank_reflInvariant` and the oddness of 1 are discharged inside.

This is generic symbolic Lean: no walker trajectory is evaluated and no packet is computed. The witnesses read
actual history: the oracles read the walker state at the return time, the presentation is chosen classically from a
finiteness theorem, and the packets are those of the reviewed packet-existence construction (classical choice per
position and the actual crossing history). Not claimed: a state-only packet generator; a uniform budget; residual
elimination; autonomous closure; infinite iteration (every statement concerns a finite list of a given length n);
eventual periodicity; a highway theorem; joint caches or vectors; executable extraction; Addendum 4.
-/

namespace TurmiteLean.Parity

/-- **The finite horizon at every odd return, from the fixed semantic hand-off.** For a block-aligned,
reflection-invariant start and an odd return i: the fixed hand-off `semanticHandoff σ₀ hb i` has the state
`observeArcs σ₀ i` and is authentic at T_i, and for every n there is a list of n packets whose captured run completes
n stages with exactly the semantic stored states `observeArcs σ₀ (i + 2 * (k + 1))`, k < n, and the final state
`observeArcs σ₀ (i + 2 * n)`, all described by the actual walker returns. -/
theorem semantic_finite_horizon {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) {i : Nat}
    (hi : i % 2 = 1) :
    (semanticHandoff σ₀ hb i).state = observeArcs σ₀ i ∧ HandoffAtReturn σ₀ hb i (semanticHandoff σ₀ hb i) ∧
      ∀ n : Nat, ∃ pks : List InputPacket, pks.length = n ∧
        (∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (semanticHandoff σ₀ hb i) pks).reached k = some h →
          StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) ∧
        (runCaptured (semanticHandoff σ₀ hb i) pks).stopped = false ∧
        (runCaptured (semanticHandoff σ₀ hb i) pks).unconsumed = [] ∧
        (runCaptured (semanticHandoff σ₀ hb i) pks).attempted = n ∧
        (runCaptured (semanticHandoff σ₀ hb i) pks).advances = n ∧
        (runCaptured (semanticHandoff σ₀ hb i) pks).receipts.length = n ∧
        (runCaptured (semanticHandoff σ₀ hb i) pks).records.length = n ∧
        (runCaptured (semanticHandoff σ₀ hb i) pks).records =
          List.ofFn (fun k : Fin n => observeArcs σ₀ (i + 2 * (k.1 + 1))) ∧
        (∀ k (hk : k < (runCaptured (semanticHandoff σ₀ hb i) pks).handoffs.length),
          HandoffAtReturn σ₀ hb (i + 2 * k + 2) ((runCaptured (semanticHandoff σ₀ hb i) pks).handoffs[k])) ∧
        (runCaptured (semanticHandoff σ₀ hb i) pks).final.state = observeArcs σ₀ (i + 2 * n) ∧
        RealisesArcs (runCaptured (semanticHandoff σ₀ hb i) pks).final.state σ₀ (i + 2 * n) ∧
        HandoffAtReturn σ₀ hb (i + 2 * n) (runCaptured (semanticHandoff σ₀ hb i) pks).final ∧
        ChainRealises σ₀ i (observeArcs σ₀ i) (runCaptured (semanticHandoff σ₀ hb i) pks).records ∧
        (∀ k (hk : k < (runCaptured (semanticHandoff σ₀ hb i) pks).records.length),
          ActualAt σ₀ hb (i + 2 * (k + 1)) ((runCaptured (semanticHandoff σ₀ hb i) pks).records[k])) ∧
        ActualAt σ₀ hb (i + 2 * n) (runCaptured (semanticHandoff σ₀ hb i) pks).final.state := by
  refine ⟨semanticHandoff_state σ₀ hb i, semanticHandoff_atReturn hb hi, fun n => ?_⟩
  rw [semanticHandoff_eq σ₀ hb i]
  obtain ⟨pks, hlen, hcond, -, hst, hun, hatt, hadv, hrcpt, hrec, hstages, hreal, hfin, -, hchain⟩ :=
    exists_packets_complete (observeArcs_realises σ₀ i) hb hi hρ (semanticPresentation_presents σ₀ hb i)
      (actualRotorOracle σ₀ hb i (observeArcs σ₀ i)) (actualRotorOracle_correct σ₀ hb i (observeArcs σ₀ i))
      (actualVisOracle σ₀ hb i (observeArcs σ₀ i).erase)
      (actualVisOracle_correct σ₀ hb i (observeArcs σ₀ i).erase) n
  have hh := handoffAtReturn_initial hb (observeArcs_realises σ₀ i) hi (semanticPresentation_presents σ₀ hb i)
    (actualRotorOracle σ₀ hb i (observeArcs σ₀ i)) (actualRotorOracle_correct σ₀ hb i (observeArcs σ₀ i))
    (actualVisOracle σ₀ hb i (observeArcs σ₀ i).erase) (actualVisOracle_correct σ₀ hb i (observeArcs σ₀ i).erase)
  have hlist := runCaptured_records_eq_ofFn hb hρ hh pks hcond
  have hstate := runCaptured_final_state_eq_observeArcs hb hρ hh pks hcond
  have hact := runCaptured_records_actual hb hρ hh pks hcond
  have hfact := runCaptured_final_actual hb hρ hh pks hcond
  subst hlen
  exact ⟨pks, rfl, hcond, hst, hun, hatt, hadv, hrcpt, hrec, hlist, hstages, hstate, hreal, hfin, hchain, hact, hfact⟩

/-- **The existential form**: one authentic hand-off with the semantic state, chosen BEFORE the horizon n, admits for
every n a list of n packets with all the conclusions of `semantic_finite_horizon`. -/
theorem exists_semantic_finite_horizon {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) {i : Nat}
    (hi : i % 2 = 1) :
    ∃ h₀ : Handoff, h₀.state = observeArcs σ₀ i ∧ HandoffAtReturn σ₀ hb i h₀ ∧
      ∀ n : Nat, ∃ pks : List InputPacket, pks.length = n ∧
        (∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
          StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) ∧
        (runCaptured h₀ pks).stopped = false ∧
        (runCaptured h₀ pks).unconsumed = [] ∧
        (runCaptured h₀ pks).attempted = n ∧
        (runCaptured h₀ pks).advances = n ∧
        (runCaptured h₀ pks).receipts.length = n ∧
        (runCaptured h₀ pks).records.length = n ∧
        (runCaptured h₀ pks).records = List.ofFn (fun k : Fin n => observeArcs σ₀ (i + 2 * (k.1 + 1))) ∧
        (∀ k (hk : k < (runCaptured h₀ pks).handoffs.length),
          HandoffAtReturn σ₀ hb (i + 2 * k + 2) ((runCaptured h₀ pks).handoffs[k])) ∧
        (runCaptured h₀ pks).final.state = observeArcs σ₀ (i + 2 * n) ∧
        RealisesArcs (runCaptured h₀ pks).final.state σ₀ (i + 2 * n) ∧
        HandoffAtReturn σ₀ hb (i + 2 * n) (runCaptured h₀ pks).final ∧
        ChainRealises σ₀ i (observeArcs σ₀ i) (runCaptured h₀ pks).records ∧
        (∀ k (hk : k < (runCaptured h₀ pks).records.length),
          ActualAt σ₀ hb (i + 2 * (k + 1)) ((runCaptured h₀ pks).records[k])) ∧
        ActualAt σ₀ hb (i + 2 * n) (runCaptured h₀ pks).final.state :=
  ⟨semanticHandoff σ₀ hb i, semantic_finite_horizon hb hρ hi⟩

/-- **The blank trajectory, from its first return, at the named semantic hand-off.** No hypothesis: the fixed
hand-off `semanticHandoff blank blank_blockAligned 1` has the state `observeArcs blank 1` and is authentic at T_1,
and for every n there is a list of n packets whose captured run completes n stages, producing exactly
`observeArcs blank (1 + 2 * (k + 1))`, k < n, and ending with `observeArcs blank (1 + 2 * n)`. -/
theorem blank_finite_horizon_semanticHandoff :
    (semanticHandoff blank blank_blockAligned 1).state = observeArcs blank 1 ∧
      HandoffAtReturn blank blank_blockAligned 1 (semanticHandoff blank blank_blockAligned 1) ∧
      ∀ n : Nat, ∃ pks : List InputPacket, pks.length = n ∧
        (∀ k (hk : k < pks.length) (h : Handoff),
          (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).reached k = some h →
            StageCompleteAt blank blank_blockAligned (1 + 2 * k) h (pks[k]'hk)) ∧
        (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).stopped = false ∧
        (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).unconsumed = [] ∧
        (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).attempted = n ∧
        (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).advances = n ∧
        (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).receipts.length = n ∧
        (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).records.length = n ∧
        (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).records =
          List.ofFn (fun k : Fin n => observeArcs blank (1 + 2 * (k.1 + 1))) ∧
        (∀ k (hk : k < (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).handoffs.length),
          HandoffAtReturn blank blank_blockAligned (1 + 2 * k + 2)
            ((runCaptured (semanticHandoff blank blank_blockAligned 1) pks).handoffs[k])) ∧
        (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).final.state = observeArcs blank (1 + 2 * n) ∧
        RealisesArcs (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).final.state blank (1 + 2 * n) ∧
        HandoffAtReturn blank blank_blockAligned (1 + 2 * n)
          (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).final ∧
        ChainRealises blank 1 (observeArcs blank 1) (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).records ∧
        (∀ k (hk : k < (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).records.length),
          ActualAt blank blank_blockAligned (1 + 2 * (k + 1))
            ((runCaptured (semanticHandoff blank blank_blockAligned 1) pks).records[k])) ∧
        ActualAt blank blank_blockAligned (1 + 2 * n)
          (runCaptured (semanticHandoff blank blank_blockAligned 1) pks).final.state :=
  semantic_finite_horizon blank_blockAligned blank_reflInvariant (by decide)

/-- **The blank trajectory, from its first return.** No hypothesis: there is one fixed authentic hand-off with the
state `observeArcs blank 1` such that, for every finite n, there is a list of n packets whose captured run completes
n stages without a stop, consumes every packet, produces exactly the records `observeArcs blank (1 + 2 * (k + 1))`,
k < n, and ends with the state `observeArcs blank (1 + 2 * n)`, every produced record and the final state described
by the actual walker returns of the blank trajectory. -/
theorem blank_finite_horizon :
    ∃ h₀ : Handoff, h₀.state = observeArcs blank 1 ∧ HandoffAtReturn blank blank_blockAligned 1 h₀ ∧
      ∀ n : Nat, ∃ pks : List InputPacket, pks.length = n ∧
        (∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
          StageCompleteAt blank blank_blockAligned (1 + 2 * k) h (pks[k]'hk)) ∧
        (runCaptured h₀ pks).stopped = false ∧
        (runCaptured h₀ pks).unconsumed = [] ∧
        (runCaptured h₀ pks).attempted = n ∧
        (runCaptured h₀ pks).advances = n ∧
        (runCaptured h₀ pks).receipts.length = n ∧
        (runCaptured h₀ pks).records.length = n ∧
        (runCaptured h₀ pks).records = List.ofFn (fun k : Fin n => observeArcs blank (1 + 2 * (k.1 + 1))) ∧
        (∀ k (hk : k < (runCaptured h₀ pks).handoffs.length),
          HandoffAtReturn blank blank_blockAligned (1 + 2 * k + 2) ((runCaptured h₀ pks).handoffs[k])) ∧
        (runCaptured h₀ pks).final.state = observeArcs blank (1 + 2 * n) ∧
        RealisesArcs (runCaptured h₀ pks).final.state blank (1 + 2 * n) ∧
        HandoffAtReturn blank blank_blockAligned (1 + 2 * n) (runCaptured h₀ pks).final ∧
        ChainRealises blank 1 (observeArcs blank 1) (runCaptured h₀ pks).records ∧
        (∀ k (hk : k < (runCaptured h₀ pks).records.length),
          ActualAt blank blank_blockAligned (1 + 2 * (k + 1)) ((runCaptured h₀ pks).records[k])) ∧
        ActualAt blank blank_blockAligned (1 + 2 * n) (runCaptured h₀ pks).final.state :=
  exists_semantic_finite_horizon blank_blockAligned blank_reflInvariant (by decide)

end TurmiteLean.Parity
