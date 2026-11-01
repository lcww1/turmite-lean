import TurmiteLean.Parity.SemanticState
import TurmiteLean.Parity.CapturedTransfer

/-!
# The outputs of every adequate finite run are the semantic stored states; independence of adequate choices

For ANY authentic initial hand-off h₀ at an odd return T_i of a block-aligned, reflection-invariant start
(`HandoffAtReturn σ₀ hb i h₀`) and ANY finite packet list satisfying the reviewed, UNCHANGED `StageCompleteAt` at
every hand-off its own captured run reaches (the k-th at the absolute index i + 2k):

* **The produced records are the semantic projections** (`runCaptured_records_eq_observeArcs`): the k-th produced
  record is exactly `observeArcs σ₀ (i + 2 * (k + 1))`; as lists (`runCaptured_records_eq_ofFn`,
  `runCaptured_records_eq_map_range`) the produced records are the n semantic projections at T_{i+2}, …, T_{i+2n};
  the final state is exactly `observeArcs σ₀ (i + 2 * pks.length)` (`runCaptured_final_state_eq_observeArcs`). The
  empty list is explicit (`runCaptured_nil_semantic`). These are DERIVED: the realisation clauses of the reviewed
  `runCaptured_sound` and `runCaptured_complete` (the premises of soundness from `stageSound_of_complete`), then
  uniqueness of the realised record (`RealisesArcs.eq_observeArcs`). Under the soundness premises alone, with a
  possible stop, every reached hand-off and every produced record still has the semantic state, and the final state
  is the projection at T_{i+2·advances} (`runCaptured_sound_semantic`). The reviewed theorems are stated for
  `Handoff.initial R₀ D o ov`; they apply to an arbitrary authentic h₀ because `Handoff.initial h₀.state
  h₀.presentation h₀.rotor h₀.vis` is h₀ by `rfl` (the reviewed `Handoff.initial_eta`): `runCaptured_sound_atReturn`
  and `runCaptured_complete_atReturn` are the reviewed conclusions restated at h₀. σ₀ and the absolute indices are
  kept throughout.
* **Actual-history form** (`ActualAt`): the ten fields of a stored state against the ACTUAL walker returns, with the
  mixed timestamps inside one state — arcs0, arcsAtt, c0, F0 against `W σ₀ (returnTime σ₀ _ j)` (return j), arcs1,
  arcsFos, c1, F1 against return j + 1, N and π pointwise on their stored domains against return j. It is exactly the
  statement of the reviewed `observeArcs_actual σ₀ hb j` with `observeArcs σ₀ j` replaced by the state
  (`actualAt_observeArcs`), it characterises realisation (`RealisesArcs.actualAt`, `ActualAt.realisesArcs`,
  `actualAt_iff_realisesArcs`, `actualAt_iff_eq_observeArcs`), and every produced record and the final state satisfy
  it at their absolute returns (`runCaptured_records_actual`, `runCaptured_final_actual`).
* **Independence of adequate choices** (`runCaptured_records_independent`): two such runs from authentic hand-offs
  at the SAME σ₀ and the SAME absolute return i — their states equal by uniqueness, their presentations and retained
  oracles possibly different — with packet lists of EQUAL length, each satisfying its own completion premise along
  its own captured run (separately generated domains, schedules, budgets and vectors; no relation between the two
  premises is assumed), produce equal stored-record lists and equal final stored states. The same-hand-off form is
  `runCaptured_records_independent_packets`; the explicit form with two initial hand-offs built from possibly
  different valid presentations and different correct oracles is `runCaptured_initial_independent`.

Not concluded: equality of presentations, packet lists, receipts, query transcripts,
request counts, costs or bounds, or retained hand-offs (the rotor and visitedness adapters); only the stored-record
list and the final stored state are compared. Not claimed: a state-only packet generator; a uniform budget; residual
elimination; autonomous closure; infinite iteration; eventual periodicity; a highway theorem; joint caches or
vectors; executable extraction; Addendum 4.
-/

namespace TurmiteLean.Parity

/-! ## The stored state against the actual walker returns -/

/-- **A stored state described by the actual walker returns of the trajectory from σ₀**, with the mixed timestamps
of one stored state: arcs0, arcsAtt, c0 and F0 against the actual walker state at the return time T_j; arcs1,
arcsFos, c1 and F1 against the actual walker state at T_{j+1}; N and π, on their stored domains, against the actual
visited set and symbol parity at T_j. Exactly the ten conjuncts of the reviewed `observeArcs_actual σ₀ hb j` with
`observeArcs σ₀ j` replaced by `R`. -/
def ActualAt (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (R : StoredArcState) : Prop :=
    R.arcs0 =
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).symbols)
        (OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).symbols) ∧
    R.arcsAtt =
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).symbols)
        (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).symbols) ∧
    R.arcs1 =
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (j + 1))).symbols)
        (OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (j + 1))).symbols) ∧
    R.arcsFos =
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (j + 1))).symbols)
        (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (j + 1))).symbols) ∧
    R.c0 = visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).symbols ∧
    R.F0 = Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).symbols ∧
    R.c1 = visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (j + 1))).symbols ∧
    R.F1 = Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (j + 1))).symbols ∧
    (∀ (x : Cell) (hx : R.erase.NDom x),
      R.N ⟨x, hx⟩ = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).visited x) ∧
    (∀ (x : Cell) (hx : R.erase.PiDom x),
      R.π ⟨x, hx⟩ =
        parity ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).symbols x))

/-- The semantic projection is described by the actual walker returns: this IS the reviewed `observeArcs_actual`. -/
theorem actualAt_observeArcs (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) :
    ActualAt σ₀ hb j (observeArcs σ₀ j) :=
  observeArcs_actual σ₀ hb j

/-- A realising record is described by the actual walker returns (it is the semantic projection). -/
theorem RealisesArcs.actualAt {R : StoredArcState} {σ₀ : SymbolField} {j : Nat} (h : RealisesArcs R σ₀ j)
    (hb : BlockAligned σ₀) : ActualAt σ₀ hb j R := by
  rw [h.eq_observeArcs]
  exact actualAt_observeArcs σ₀ hb j

/-- Conversely, a stored state described by the actual walker returns realises the return, through the reviewed
return-state identities `W_returnTime_symbols` and `W_returnTime_visited`. -/
theorem ActualAt.realisesArcs {σ₀ : SymbolField} {hb : BlockAligned σ₀} {j : Nat} {R : StoredArcState}
    (hA : ActualAt σ₀ hb j R) : RealisesArcs R σ₀ j := by
  obtain ⟨e0, eA, e1, eF, ec0, eF0, ec1, eF1, hN, hπ⟩ := hA
  rw [W_returnTime_symbols σ₀ hb j] at e0 eA ec0 eF0 hπ
  rw [W_returnTime_symbols σ₀ hb (j + 1)] at e1 eF ec1 eF1
  rw [W_returnTime_visited σ₀ hb j] at hN
  exact ⟨e0, eA, e1, eF, ec0, eF0, ec1, eF1, hN, hπ⟩

/-- The actual-history description characterises realisation. -/
theorem actualAt_iff_realisesArcs {σ₀ : SymbolField} (hb : BlockAligned σ₀) (j : Nat) (R : StoredArcState) :
    ActualAt σ₀ hb j R ↔ RealisesArcs R σ₀ j :=
  ⟨ActualAt.realisesArcs, fun h => h.actualAt hb⟩

/-- The actual-history description determines the stored state: it holds exactly of `observeArcs σ₀ j`. -/
theorem actualAt_iff_eq_observeArcs {σ₀ : SymbolField} (hb : BlockAligned σ₀) (j : Nat) (R : StoredArcState) :
    ActualAt σ₀ hb j R ↔ R = observeArcs σ₀ j :=
  (actualAt_iff_realisesArcs hb j R).trans (realisesArcs_iff_eq R σ₀ j)

/-! ## The reviewed captured guarantees at an arbitrary authentic hand-off -/

section AtReturn
variable {σ₀ : SymbolField} {i : Nat} {h₀ : Handoff}

/-- **The reviewed `runCaptured_sound` at an arbitrary authentic hand-off** h₀ at T_i: its five components are the
base hypotheses of the reviewed theorem with R₀ := h₀.state, D := h₀.presentation, o := h₀.rotor, ov := h₀.vis, and
`Handoff.initial h₀.state h₀.presentation h₀.rotor h₀.vis` is h₀ by `rfl` (`Handoff.initial_eta`). -/
theorem runCaptured_sound_atReturn (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (hh : HandoffAtReturn σ₀ hb i h₀)
    (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    (∀ k (h : Handoff), (runCaptured h₀ pks).reached k = some h → HandoffAtReturn σ₀ hb (i + 2 * k) h) ∧
      (∀ k (hk : k < (runCaptured h₀ pks).handoffs.length),
        HandoffAtReturn σ₀ hb (i + 2 * (k + 1)) ((runCaptured h₀ pks).handoffs[k])) ∧
      (∀ k (hk : k < (runCaptured h₀ pks).records.length),
        RealisesArcs ((runCaptured h₀ pks).records[k]) σ₀ (i + 2 * (k + 1))) ∧
      (∀ k ≤ (runCaptured h₀ pks).advances, ChainRealises σ₀ i h₀.state ((runCaptured h₀ pks).records.take k)) ∧
      HandoffAtReturn σ₀ hb (i + 2 * (runCaptured h₀ pks).advances) (runCaptured h₀ pks).final := by
  obtain ⟨hR, hi, hD, ho, hov⟩ := hh
  have e : Handoff.initial h₀.state h₀.presentation h₀.rotor h₀.vis = h₀ := Handoff.initial_eta h₀
  have hs : ∀ k (hk : k < pks.length) (h : Handoff),
      (runCaptured (Handoff.initial h₀.state h₀.presentation h₀.rotor h₀.vis) pks).reached k = some h →
        StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk) := by
    rw [e]
    exact hstages
  have h1 := runCaptured_sound hR hb hi hρ hD h₀.rotor ho h₀.vis hov pks hs
  rw [e] at h1
  exact h1

/-- **The reviewed `runCaptured_complete` at an arbitrary authentic hand-off** h₀ at T_i (as above, through
`Handoff.initial_eta`), with the reviewed `runCaptured_complete_receipts` count and `runCaptured_complete_stages`. -/
theorem runCaptured_complete_atReturn (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (hh : HandoffAtReturn σ₀ hb i h₀) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    (runCaptured h₀ pks).stopped = false ∧
      (runCaptured h₀ pks).advances = pks.length ∧
      (runCaptured h₀ pks).attempted = pks.length ∧
      (runCaptured h₀ pks).unconsumed = [] ∧
      (runCaptured h₀ pks).receipts.length = pks.length ∧
      (runCaptured h₀ pks).records.length = pks.length ∧
      (∀ k (hk : k < (runCaptured h₀ pks).handoffs.length),
        HandoffAtReturn σ₀ hb (i + 2 * k + 2) ((runCaptured h₀ pks).handoffs[k])) ∧
      RealisesArcs (runCaptured h₀ pks).final.state σ₀ (i + 2 * pks.length) ∧
      HandoffAtReturn σ₀ hb (i + 2 * pks.length) (runCaptured h₀ pks).final ∧
      (runCaptured h₀ pks).final.state = chainRecord h₀.state (runCaptured h₀ pks).records ∧
      ChainRealises σ₀ i h₀.state (runCaptured h₀ pks).records := by
  obtain ⟨hR, hi, hD, ho, hov⟩ := hh
  have e : Handoff.initial h₀.state h₀.presentation h₀.rotor h₀.vis = h₀ := Handoff.initial_eta h₀
  have hc : ∀ k (hk : k < pks.length) (h : Handoff),
      (runCaptured (Handoff.initial h₀.state h₀.presentation h₀.rotor h₀.vis) pks).reached k = some h →
        StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk) := by
    rw [e]
    exact hcond
  have h1 := runCaptured_complete hR hb hi hρ hD h₀.rotor ho h₀.vis hov pks hc
  have h2 := (runCaptured_complete_receipts hR hb hi hρ hD h₀.rotor ho h₀.vis hov pks hc).1
  have h3 := runCaptured_complete_stages hR hb hi hρ hD h₀.rotor ho h₀.vis hov pks hc
  rw [e] at h1 h2 h3
  obtain ⟨hst, hadv, hatt, hun, hrec, hreal, hfin, hstate, hchain⟩ := h1
  exact ⟨hst, hadv, hatt, hun, h2, hrec, h3, hreal, hfin, hstate, hchain⟩

end AtReturn

/-! ## The outputs of every adequate finite run -/

section Outputs
variable {σ₀ : SymbolField} {i : Nat} {h₀ : Handoff}

/-- **Under the soundness premises alone** (a stop allowed): every hand-off the captured run reaches after k advances
has the state `observeArcs σ₀ (i + 2 * k)`; every produced record, the k-th at T_{i+2(k+1)}, is
`observeArcs σ₀ (i + 2 * (k + 1))`; the final state is `observeArcs σ₀ (i + 2 * advances)`. -/
theorem runCaptured_sound_semantic (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (hh : HandoffAtReturn σ₀ hb i h₀)
    (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    (∀ k (h : Handoff), (runCaptured h₀ pks).reached k = some h → h.state = observeArcs σ₀ (i + 2 * k)) ∧
      (∀ k (hk : k < (runCaptured h₀ pks).records.length),
        (runCaptured h₀ pks).records[k] = observeArcs σ₀ (i + 2 * (k + 1))) ∧
      (runCaptured h₀ pks).final.state = observeArcs σ₀ (i + 2 * (runCaptured h₀ pks).advances) := by
  obtain ⟨hreach, -, hrec, -, hfin⟩ := runCaptured_sound_atReturn hb hρ hh pks hstages
  exact ⟨fun k h he => (hreach k h he).state_eq_observeArcs, fun k hk => (hrec k hk).eq_observeArcs,
    hfin.state_eq_observeArcs⟩

/-- **Every produced record of an adequate run is the semantic projection at its return**: under the unchanged
`StageCompleteAt` at every hand-off the captured run reaches, the k-th produced record is exactly
`observeArcs σ₀ (i + 2 * (k + 1))`. Derived from the reviewed soundness (the premises from `stageSound_of_complete`)
and uniqueness of the realised record; no equality of outputs is assumed. -/
theorem runCaptured_records_eq_observeArcs (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (hh : HandoffAtReturn σ₀ hb i h₀) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    ∀ k (hk : k < (runCaptured h₀ pks).records.length),
      (runCaptured h₀ pks).records[k] = observeArcs σ₀ (i + 2 * (k + 1)) :=
  (runCaptured_sound_semantic hb hρ hh pks (fun k hk h he => stageSound_of_complete (hcond k hk h he))).2.1

/-- **The final state of an adequate run is the semantic projection at T_{i+2n}**, n the number of packets (the
reviewed `runCaptured_complete` and uniqueness). -/
theorem runCaptured_final_state_eq_observeArcs (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (hh : HandoffAtReturn σ₀ hb i h₀) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    (runCaptured h₀ pks).final.state = observeArcs σ₀ (i + 2 * pks.length) := by
  obtain ⟨-, -, -, -, -, -, -, hreal, -⟩ := runCaptured_complete_atReturn hb hρ hh pks hcond
  exact hreal.eq_observeArcs

/-- **The produced record list is the list of the n semantic projections** at T_{i+2}, …, T_{i+2n}. -/
theorem runCaptured_records_eq_ofFn (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (hh : HandoffAtReturn σ₀ hb i h₀) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    (runCaptured h₀ pks).records = List.ofFn (fun k : Fin pks.length => observeArcs σ₀ (i + 2 * (k.1 + 1))) := by
  obtain ⟨-, -, -, -, -, hrec, -⟩ := runCaptured_complete_atReturn hb hρ hh pks hcond
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact hrec
  · intro k h1 _
    rw [List.getElem_ofFn]
    exact runCaptured_records_eq_observeArcs hb hρ hh pks hcond k h1

/-- The same list, indexed by `List.range`. -/
theorem runCaptured_records_eq_map_range (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (hh : HandoffAtReturn σ₀ hb i h₀) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    (runCaptured h₀ pks).records = (List.range pks.length).map (fun k => observeArcs σ₀ (i + 2 * (k + 1))) := by
  obtain ⟨-, -, -, -, -, hrec, -⟩ := runCaptured_complete_atReturn hb hρ hh pks hcond
  apply List.ext_getElem
  · rw [List.length_map, List.length_range]
    exact hrec
  · intro k h1 _
    rw [List.getElem_map, List.getElem_range]
    exact runCaptured_records_eq_observeArcs hb hρ hh pks hcond k h1

/-- **The empty list**: no record is produced, the final hand-off is h₀ itself, and its state — like the state of
every authentic hand-off at T_i — is `observeArcs σ₀ i`. -/
theorem runCaptured_nil_semantic (hb : BlockAligned σ₀) (hh : HandoffAtReturn σ₀ hb i h₀) :
    (runCaptured h₀ []).records = [] ∧ (runCaptured h₀ []).final = h₀ ∧
      (runCaptured h₀ []).final.state = observeArcs σ₀ i ∧ h₀.state = observeArcs σ₀ i := by
  rw [runCaptured_nil]
  exact ⟨rfl, rfl, hh.state_eq_observeArcs, hh.state_eq_observeArcs⟩

/-- **Every produced record is described by the actual walker returns** at its absolute return, with the mixed
timestamps of `ActualAt`. -/
theorem runCaptured_records_actual (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (hh : HandoffAtReturn σ₀ hb i h₀) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    ∀ k (hk : k < (runCaptured h₀ pks).records.length),
      ActualAt σ₀ hb (i + 2 * (k + 1)) ((runCaptured h₀ pks).records[k]) := by
  intro k hk
  rw [runCaptured_records_eq_observeArcs hb hρ hh pks hcond k hk]
  exact actualAt_observeArcs σ₀ hb (i + 2 * (k + 1))

/-- **The final state is described by the actual walker returns** at T_{i+2n}. -/
theorem runCaptured_final_actual (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (hh : HandoffAtReturn σ₀ hb i h₀) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    ActualAt σ₀ hb (i + 2 * pks.length) (runCaptured h₀ pks).final.state := by
  rw [runCaptured_final_state_eq_observeArcs hb hρ hh pks hcond]
  exact actualAt_observeArcs σ₀ hb (i + 2 * pks.length)

end Outputs

/-! ## Independence of adequate packet choices -/

/-- **Independence of adequate choices.** Two captured runs from authentic hand-offs h₀ and h₀' at the SAME absolute
return T_i of the SAME start σ₀ — presentations and retained oracles possibly different —, with packet lists of
EQUAL length, each satisfying the unchanged `StageCompleteAt` at every hand-off ITS OWN captured run reaches
(separately generated domains, schedules, budgets and vectors; no relation between the two premises), produce equal
stored-record lists and equal final stored states. Not concluded: equality of presentations, packet lists,
receipts, query transcripts, request counts, costs or bounds, or retained hand-offs. -/
theorem runCaptured_records_independent {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) {i : Nat}
    {h₀ h₀' : Handoff} (hh : HandoffAtReturn σ₀ hb i h₀) (hh' : HandoffAtReturn σ₀ hb i h₀')
    {pks pks' : List InputPacket} (hlen : pks.length = pks'.length)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk))
    (hcond' : ∀ k (hk : k < pks'.length) (h : Handoff), (runCaptured h₀' pks').reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks'[k]'hk)) :
    (runCaptured h₀ pks).records = (runCaptured h₀' pks').records ∧
      (runCaptured h₀ pks).final.state = (runCaptured h₀' pks').final.state := by
  rw [runCaptured_records_eq_map_range hb hρ hh pks hcond, runCaptured_records_eq_map_range hb hρ hh' pks' hcond',
    runCaptured_final_state_eq_observeArcs hb hρ hh pks hcond,
    runCaptured_final_state_eq_observeArcs hb hρ hh' pks' hcond', hlen]
  exact ⟨rfl, rfl⟩

/-- **One authentic hand-off, two adequate packet lists of equal length**: equal stored-record lists and final
stored states (the packet lists, receipts and transcripts are not compared). -/
theorem runCaptured_records_independent_packets {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    {i : Nat} {h₀ : Handoff} (hh : HandoffAtReturn σ₀ hb i h₀) {pks pks' : List InputPacket}
    (hlen : pks.length = pks'.length)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured h₀ pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk))
    (hcond' : ∀ k (hk : k < pks'.length) (h : Handoff), (runCaptured h₀ pks').reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks'[k]'hk)) :
    (runCaptured h₀ pks).records = (runCaptured h₀ pks').records ∧
      (runCaptured h₀ pks).final.state = (runCaptured h₀ pks').final.state :=
  runCaptured_records_independent hb hρ hh hh hlen hcond hcond'

/-- **Two initial hand-offs from possibly different valid presentations and different correct oracles.** Records
R₀ and R₀' both realising T_i, presented by D and D', with correct restricted oracles at T_i each: R₀ = R₀', and the
captured runs of two adequate packet lists of equal length produce equal stored-record lists and equal final stored
states. Nothing is concluded about D and D', the oracles, the packet lists, receipts or transcripts. -/
theorem runCaptured_initial_independent {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) {i : Nat}
    (hi : i % 2 = 1) {R₀ R₀' : StoredArcState} {D D' : List Cell} (hR : RealisesArcs R₀ σ₀ i)
    (hR' : RealisesArcs R₀' σ₀ i) (hD : PresentsOld R₀ D) (hD' : PresentsOld R₀' D')
    (o : {c : Cell // ¬ R₀.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R₀ o)
    (o' : {c : Cell // ¬ R₀'.Material c} → Rotor) (ho' : RotorOracleCorrect σ₀ hb i R₀' o')
    (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R₀.erase ov)
    (ov' : {u : Cell // ¬ R₀'.erase.NDom u} → Bool) (hov' : VisOracleCorrect σ₀ hb i R₀'.erase ov')
    {pks pks' : List InputPacket} (hlen : pks.length = pks'.length)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk))
    (hcond' : ∀ k (hk : k < pks'.length) (h : Handoff),
      (runCaptured (Handoff.initial R₀' D' o' ov') pks').reached k = some h →
        StageCompleteAt σ₀ hb (i + 2 * k) h (pks'[k]'hk)) :
    R₀ = R₀' ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).records =
        (runCaptured (Handoff.initial R₀' D' o' ov') pks').records ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).final.state =
        (runCaptured (Handoff.initial R₀' D' o' ov') pks').final.state :=
  ⟨hR.unique hR', runCaptured_records_independent hb hρ (handoffAtReturn_initial hb hR hi hD o ho ov hov)
    (handoffAtReturn_initial hb hR' hi hD' o' ho' ov' hov') hlen hcond hcond'⟩

end TurmiteLean.Parity
