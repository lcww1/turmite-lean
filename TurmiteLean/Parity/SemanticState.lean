import TurmiteLean.Parity.IterationSoundness

/-!
# The realised stored state is the semantic projection; an authentic initial hand-off from the semantics

**Uniqueness of the realised record.** `RealisesArcs R σ₀ i` determines `R` completely: `R = observeArcs σ₀ i`
(`RealisesArcs.eq_observeArcs`), with the equivalence `realisesArcs_iff_eq` and the uniqueness corollary
`RealisesArcs.unique`. The proof identifies all ten stored fields: the eight non-dependent ones first — the arc
fields arcs0, arcsAtt, arcs1, arcsFos before anything else, since the domains of N and π are derived from arcs0,
arcs1 and arcsFos — then N and π, which after the arc fields are identified live on exactly the domains of the
fields of `observeArcs σ₀ i`, so their pointwise equalities on those domains are equalities of functions. No
off-domain default is added and nothing is weakened to agreement on queried cells. `RealisesArcs.fields_eq`
lists the ten equalities one by one, the partial fields with their domain membership transported through the arc
fields (`RealisesArcs.nDom_iff`, `RealisesArcs.piDom_iff`). Timestamps, as in the reviewed definitions: arcs0,
arcsAtt, c0 and F0 describe the return T_i; arcs1, arcsFos, c1 and F1 describe T_{i+1}; N and π are the
restricted actual-history fields at T_i (the visited set and the symbol parity of the return T_i, on dom(N) and Π).

`observeArcs σ₀ i` is used unchanged. It is a SEMANTIC PROJECTION from the actual history of the trajectory from
σ₀ (the registered arcs of the actual stage tilings, the stage counts and exchange sets, the actual visited set and
symbol parity), not a constructor from stored data: what is proved here is that realisation leaves no freedom in
the stored record, not that the record can be computed from anything stored.

**An authentic initial hand-off from the semantics.** For a block-aligned start and an odd return i:

* `actualRotorOracle σ₀ hb i R` and `actualVisOracle σ₀ hb i S` are the restricted rotor and visitedness oracles on
  exactly the reviewed domains (`{c // ¬ R.Material c}`, `{u // ¬ S.NDom u}`). They READ ACTUAL HISTORY in their
  definitions — the rotor and the visited flag of the actual walker state `W σ₀ (returnTime σ₀ _ i)` at the return
  time — and are witnesses for the adequacy theorems, not implementations from stored data. Their correctness
  (`actualRotorOracle_correct`, `actualVisOracle_correct`) holds by definition; the stage forms through the reviewed
  return-state identities `W_returnTime_symbols` and `W_returnTime_visited` are `actualRotorOracle_eq_lapIter` and
  `actualVisOracle_eq_visitedIter`.
* `semanticPresentation σ₀ hb i` is a finite presentation of the old stored domain of `observeArcs σ₀ i`, chosen
  with `Classical.choose` from the reviewed finiteness theorem `exists_presentation` applied to
  `observeArcs_realises σ₀ i` (`semanticPresentation_presents`): derived, not assumed.
* `semanticHandoff σ₀ hb i` is the reviewed `Handoff.initial` of these four data. It is ONE FIXED DEFINITION of σ₀,
  hb and i — its presentation and root oracles are fixed before any quantification over a finite horizon. Its state
  is `observeArcs σ₀ i` (`semanticHandoff_state`, by `rfl`) and it is authentic at T_i
  (`semanticHandoff_atReturn`, through the reviewed `handoffAtReturn_initial`); `exists_semanticHandoff` is the
  existential form. No hypothesis that a presentation, correct oracles or a realising record exist is introduced:
  each is constructed from the reviewed results.

Every authentic hand-off has the semantic state (`HandoffAtReturn.state_eq_observeArcs`), so two authentic hand-offs
at one return have equal states (`HandoffAtReturn.state_unique`); nothing is said about their presentations or
retained oracles.

Not claimed: a state-only constructor of the stored record, of a presentation or of the oracles; executable
extraction; anything about runs (see `SemanticAdequacy.lean` and `SemanticHorizon.lean`).
-/

namespace TurmiteLean.Parity

/-! ## The realised stored state is unique -/

/-- **A realising record is the semantic projection.** If `R` realises the return T_i of σ₀, then `R` is
`observeArcs σ₀ i`, all ten fields included. The eight non-dependent fields are identified first, the arc fields
before the others (the types of N and π depend on arcs0, arcs1 and arcsFos); after these substitutions N and π are
functions on exactly the domains of the fields of `observeArcs σ₀ i`, and the realisation clauses on those domains
make them equal as functions. arcs0, arcsAtt, c0, F0 describe T_i; arcs1, arcsFos, c1, F1 describe T_{i+1}; N and π
are the restricted actual-history fields at T_i. -/
theorem RealisesArcs.eq_observeArcs {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (h : RealisesArcs R σ₀ i) :
    R = observeArcs σ₀ i := by
  cases R with
  | mk arcs0 c0 F0 arcsAtt arcs1 c1 F1 arcsFos N π =>
    obtain ⟨e0, eA, e1, eF, ec0, eF0, ec1, eF1, hN, hπ⟩ := h
    have e0' : arcs0 = arcsOf (tiling (lapIter i σ₀)) (OnGamma (lapIter i σ₀)) := e0
    have eA' : arcsAtt = arcsOf (tiling (lapIter i σ₀)) (OnCompanion (lapIter i σ₀)) := eA
    have e1' : arcs1 = arcsOf (tiling (lapIter (i + 1) σ₀)) (OnGamma (lapIter (i + 1) σ₀)) := e1
    have eF' : arcsFos = arcsOf (tiling (lapIter (i + 1) σ₀)) (OnCompanion (lapIter (i + 1) σ₀)) := eF
    have ec0' : c0 = visitCount (lapIter i σ₀) := ec0
    have eF0' : F0 = Exchanged (lapIter i σ₀) := eF0
    have ec1' : c1 = visitCount (lapIter (i + 1) σ₀) := ec1
    have eF1' : F1 = Exchanged (lapIter (i + 1) σ₀) := eF1
    clear e0 eA e1 eF ec0 eF0 ec1 eF1
    subst e0' eA' e1' eF'
    subst ec0' eF0' ec1' eF1'
    have hN' : N = fun x => visitedIter i σ₀ emptyVisited x.val := funext fun x => hN x.val x.property
    have hπ' : π = fun x => parity (lapIter i σ₀ x.val) := funext fun x => hπ x.val x.property
    clear hN hπ
    subst hN' hπ'
    rfl

/-- **Realisation is equality with the semantic projection.** -/
theorem realisesArcs_iff_eq (R : StoredArcState) (σ₀ : SymbolField) (i : Nat) :
    RealisesArcs R σ₀ i ↔ R = observeArcs σ₀ i := by
  constructor
  · exact RealisesArcs.eq_observeArcs
  · intro e
    subst e
    exact observeArcs_realises σ₀ i

/-- **Uniqueness**: two records realising the same return of the same start are equal. -/
theorem RealisesArcs.unique {R R' : StoredArcState} {σ₀ : SymbolField} {i : Nat} (h : RealisesArcs R σ₀ i)
    (h' : RealisesArcs R' σ₀ i) : R = R' :=
  h.eq_observeArcs.trans h'.eq_observeArcs.symm

/-- The stored dom(N) of a realising record is that of `observeArcs σ₀ i`: dom(N) is derived from the three arc
fields arcs0, arcs1 and arcsFos, which are identified first. -/
theorem RealisesArcs.nDom_iff {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (h : RealisesArcs R σ₀ i)
    (x : Cell) : R.erase.NDom x ↔ (observeArcs σ₀ i).erase.NDom x := by
  show ObsN (arcHalfEdges R.arcs0) (arcHalfEdges R.arcs1) (arcHalfEdges R.arcsFos) x ↔
    ObsN (arcHalfEdges (observeArcs σ₀ i).arcs0) (arcHalfEdges (observeArcs σ₀ i).arcs1)
      (arcHalfEdges (observeArcs σ₀ i).arcsFos) x
  rw [h.arcs0, h.arcs1, h.arcsFos]
  exact Iff.rfl

/-- The stored Π domain of a realising record is that of `observeArcs σ₀ i`, likewise through the arc fields. -/
theorem RealisesArcs.piDom_iff {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (h : RealisesArcs R σ₀ i)
    (x : Cell) : R.erase.PiDom x ↔ (observeArcs σ₀ i).erase.PiDom x := by
  show ObsPi (arcHalfEdges R.arcs0) (arcHalfEdges R.arcs1) (arcHalfEdges R.arcsFos) x ↔
    ObsPi (arcHalfEdges (observeArcs σ₀ i).arcs0) (arcHalfEdges (observeArcs σ₀ i).arcs1)
      (arcHalfEdges (observeArcs σ₀ i).arcsFos) x
  rw [h.arcs0, h.arcs1, h.arcsFos]
  exact Iff.rfl

/-- **The ten stored fields, one by one.** For a record realising T_i: arcs0, arcsAtt, c0 and F0 (return T_i) and
arcs1, arcsFos, c1 and F1 (return T_{i+1}) are the corresponding fields of `observeArcs σ₀ i`; N and π (restricted
actual-history fields at T_i) agree with the fields of `observeArcs σ₀ i` at EVERY cell of their domains, the
membership transported through the arc-field equalities (`RealisesArcs.nDom_iff`, `RealisesArcs.piDom_iff`). -/
theorem RealisesArcs.fields_eq {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (h : RealisesArcs R σ₀ i) :
    R.arcs0 = (observeArcs σ₀ i).arcs0 ∧ R.arcsAtt = (observeArcs σ₀ i).arcsAtt ∧
      R.c0 = (observeArcs σ₀ i).c0 ∧ R.F0 = (observeArcs σ₀ i).F0 ∧
      R.arcs1 = (observeArcs σ₀ i).arcs1 ∧ R.arcsFos = (observeArcs σ₀ i).arcsFos ∧
      R.c1 = (observeArcs σ₀ i).c1 ∧ R.F1 = (observeArcs σ₀ i).F1 ∧
      (∀ (x : Cell) (hx : R.erase.NDom x), R.N ⟨x, hx⟩ = (observeArcs σ₀ i).N ⟨x, (h.nDom_iff x).mp hx⟩) ∧
      (∀ (x : Cell) (hx : R.erase.PiDom x), R.π ⟨x, hx⟩ = (observeArcs σ₀ i).π ⟨x, (h.piDom_iff x).mp hx⟩) :=
  ⟨h.arcs0, h.arcsAtt, h.c0, h.F0, h.arcs1, h.arcsFos, h.c1, h.F1, h.N, h.π⟩

/-! ## The actual restricted oracles: witnesses that read actual history -/

/-- **The actual restricted rotor oracle at T_i.** At a cell outside the material of `R` (the reviewed oracle
domain) it answers the rotor of the ACTUAL walker state at the return time T_i of the trajectory from σ₀. It reads
actual history by definition: a witness for the adequacy theorems, not an implementation from stored data. -/
noncomputable def actualRotorOracle (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState) :
    {c : Cell // ¬ R.Material c} → Rotor :=
  fun c => rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols c.val)

/-- The actual rotor oracle is correct at T_i, by definition. -/
theorem actualRotorOracle_correct (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState) :
    RotorOracleCorrect σ₀ hb i R (actualRotorOracle σ₀ hb i R) :=
  fun _ => rfl

/-- The actual rotor oracle answers the stage rotor `rotorOf (lapIter i σ₀ c)`, through the reviewed return-state
identity `W_returnTime_symbols`. -/
theorem actualRotorOracle_eq_lapIter (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (c : {c : Cell // ¬ R.Material c}) : actualRotorOracle σ₀ hb i R c = rotorOf (lapIter i σ₀ c.val) := by
  show rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols c.val) = _
  rw [W_returnTime_symbols σ₀ hb i]

/-- **The actual restricted visitedness oracle at T_i.** At a cell outside dom(N) of `S` (the reviewed oracle
domain) it answers the visited flag of the ACTUAL walker state at the return time T_i. It reads actual history by
definition: a witness for the adequacy theorems, not an implementation from stored data. -/
noncomputable def actualVisOracle (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (S : ObservableState) :
    {u : Cell // ¬ S.NDom u} → Bool :=
  fun u => (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u.val

/-- The actual visitedness oracle is correct at T_i, by definition. -/
theorem actualVisOracle_correct (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (S : ObservableState) :
    VisOracleCorrect σ₀ hb i S (actualVisOracle σ₀ hb i S) :=
  fun _ => rfl

/-- The actual visitedness oracle answers the stage visited set `visitedIter i σ₀ emptyVisited`, through the
reviewed return-state identity `W_returnTime_visited`. -/
theorem actualVisOracle_eq_visitedIter (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (S : ObservableState)
    (u : {u : Cell // ¬ S.NDom u}) : actualVisOracle σ₀ hb i S u = visitedIter i σ₀ emptyVisited u.val := by
  show (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u.val = _
  rw [W_returnTime_visited σ₀ hb i]

/-! ## The semantic presentation and the semantic hand-off -/

/-- **A finite presentation of the old stored domain of `observeArcs σ₀ i`**, chosen with `Classical.choose` from
the reviewed finiteness theorem `exists_presentation` at `observeArcs_realises σ₀ i`. Derived, not assumed; which
list is chosen (order, duplicates) is immaterial to everything below. -/
noncomputable def semanticPresentation (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) : List Cell :=
  Classical.choose (exists_presentation (observeArcs_realises σ₀ i) hb)

/-- The semantic presentation presents `observeArcs σ₀ i` (`Classical.choose_spec`). -/
theorem semanticPresentation_presents (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) :
    PresentsOld (observeArcs σ₀ i) (semanticPresentation σ₀ hb i) :=
  Classical.choose_spec (exists_presentation (observeArcs_realises σ₀ i) hb)

/-- **The semantic hand-off at T_i**: the reviewed `Handoff.initial` of the semantic projection, its semantic
presentation and the actual restricted oracles. One fixed definition of σ₀, hb and i — chosen before, and
independently of, any finite horizon. -/
noncomputable def semanticHandoff (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) : Handoff :=
  Handoff.initial (observeArcs σ₀ i) (semanticPresentation σ₀ hb i) (actualRotorOracle σ₀ hb i (observeArcs σ₀ i))
    (actualVisOracle σ₀ hb i (observeArcs σ₀ i).erase)

section SemanticHandoffFacts
variable (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat)

/-- The semantic hand-off, by definition. -/
theorem semanticHandoff_eq :
    semanticHandoff σ₀ hb i = Handoff.initial (observeArcs σ₀ i) (semanticPresentation σ₀ hb i)
      (actualRotorOracle σ₀ hb i (observeArcs σ₀ i)) (actualVisOracle σ₀ hb i (observeArcs σ₀ i).erase) := rfl
/-- Its state is the semantic projection `observeArcs σ₀ i`. -/
theorem semanticHandoff_state : (semanticHandoff σ₀ hb i).state = observeArcs σ₀ i := rfl
/-- Its presentation is the classically chosen `semanticPresentation σ₀ hb i`. -/
theorem semanticHandoff_presentation : (semanticHandoff σ₀ hb i).presentation = semanticPresentation σ₀ hb i := rfl
/-- Its root rotor oracle is the actual restricted rotor oracle at T_i (it reads actual history). -/
theorem semanticHandoff_rotor :
    (semanticHandoff σ₀ hb i).rotor = actualRotorOracle σ₀ hb i (observeArcs σ₀ i) := rfl
/-- Its root visitedness oracle is the actual restricted visitedness oracle at T_i (it reads actual history). -/
theorem semanticHandoff_vis : (semanticHandoff σ₀ hb i).vis = actualVisOracle σ₀ hb i (observeArcs σ₀ i).erase := rfl

end SemanticHandoffFacts

/-- **The semantic hand-off is authentic at every odd return**: its record realises T_i (`observeArcs_realises`),
its presentation presents it (`semanticPresentation_presents`), and its oracles are correct at T_i
(`actualRotorOracle_correct`, `actualVisOracle_correct`) — through the reviewed `handoffAtReturn_initial`. -/
theorem semanticHandoff_atReturn {σ₀ : SymbolField} (hb : BlockAligned σ₀) {i : Nat} (hi : i % 2 = 1) :
    HandoffAtReturn σ₀ hb i (semanticHandoff σ₀ hb i) :=
  handoffAtReturn_initial hb (observeArcs_realises σ₀ i) hi (semanticPresentation_presents σ₀ hb i)
    (actualRotorOracle σ₀ hb i (observeArcs σ₀ i)) (actualRotorOracle_correct σ₀ hb i (observeArcs σ₀ i))
    (actualVisOracle σ₀ hb i (observeArcs σ₀ i).erase) (actualVisOracle_correct σ₀ hb i (observeArcs σ₀ i).erase)

/-- **An authentic hand-off with the semantic state exists at every odd return** of a block-aligned start. -/
theorem exists_semanticHandoff {σ₀ : SymbolField} (hb : BlockAligned σ₀) {i : Nat} (hi : i % 2 = 1) :
    ∃ h : Handoff, h.state = observeArcs σ₀ i ∧ HandoffAtReturn σ₀ hb i h :=
  ⟨semanticHandoff σ₀ hb i, semanticHandoff_state σ₀ hb i, semanticHandoff_atReturn hb hi⟩

/-! ## Every authentic hand-off has the semantic state -/

/-- **The state of an authentic hand-off at T_j is `observeArcs σ₀ j`** (from its realisation clause). -/
theorem HandoffAtReturn.state_eq_observeArcs {σ₀ : SymbolField} {hb : BlockAligned σ₀} {j : Nat} {h : Handoff}
    (hh : HandoffAtReturn σ₀ hb j h) : h.state = observeArcs σ₀ j :=
  hh.1.eq_observeArcs

/-- Two authentic hand-offs at the same return of the same start have equal states. Their presentations and
retained oracles are not compared. -/
theorem HandoffAtReturn.state_unique {σ₀ : SymbolField} {hb : BlockAligned σ₀} {j : Nat} {h h' : Handoff}
    (hh : HandoffAtReturn σ₀ hb j h) (hh' : HandoffAtReturn σ₀ hb j h') : h.state = h'.state :=
  hh.1.unique hh'.1

end TurmiteLean.Parity
