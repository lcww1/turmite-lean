import TurmiteLean.Parity.ComponentToggle
import TurmiteLean.Parity.RequestLocalisation
import TurmiteLean.Parity.RequestClosure
import TurmiteLean.Parity.SemanticState

/-!
# The certified twin of an emitted request

For an actually emitted request — a recorded input `hin : (traceDX R o ov a ctx c fuel).input = some (req, v)`, with
the geometric hypotheses `hR : RealisesArcs R σ₀ i`, `hb : BlockAligned σ₀`, `ho : RotorOracleCorrect σ₀ hb i R o`
and a correct visitedness oracle `hov : VisOracleCorrect σ₀ hb i R.erase ov` — at the return T_i of the start σ₀
(σ₀ and the absolute index i are kept; nothing is restarted), put σ := `lapIter i σ₀` and
V := `visitedIter i σ₀ emptyVisited`; the twin is `toggleComponent σ req.entry`.

* `traceDX_input_stageAnchorFree`: `StageAnchorFree σ V req.entry`, DERIVED from the reviewed request localisation
  `traceDX_input_certificate` (the clauses of `ComponentCertificate.cells`, with `lapIter_succ'` for the i+1 forms)
  and the reviewed visitedness `traceDX_input_visited`, which is where `hov` is used.
* `traceDX_input_twin_record`: the twin's stored stage record is R itself (`certified_twin` with
  `observeArcs_eq_stageRecord` and `RealisesArcs.eq_observeArcs`).
* `twin_rotorOracle`: a correct rotor oracle also answers the twin's rotors (for the toggle of ANY component; only
  `hb` and `ho` are used); `twin_visOracle`: a correct visitedness oracle answers V, which is the twin's visited set
  by construction (only `hb` and `hov`).
* `traceDX_input_twin_certificate`: the twin carries a certificate with the origin label `originIter i 0` whose
  label at every half-edge q is `historyParity σ₀ hb i q + memInd σ req.entry q` — the complement
  `historyParity σ₀ hb i req.entry + 1` at `req.entry`, the actual label off the request's component;
  `traceDX_input_twin_certificate_odd` (with `hi : i % 2 = 1`, its only use) gives the origin label 1 of the
  operational layer's convention. `traceDX_input_twin` bundles the record, both oracle answers and the certificate.
* `traceDX_input_twin_answer` (with `ha : AnswerCorrect σ₀ hb i req v`, its only use): the one statement in which the
  recorded value `v` meets a label. `req.entry`, the recorded `v` (which is `a req` by the reviewed
  `traceDX_input_closure`) and the actual label `historyParity σ₀ hb i req.entry` are kept distinct; without `ha`,
  `v` need not equal the label.
* `blank_traceDX_input_twin`: the bundle at σ₀ := `blank`, hb := `blank_blockAligned`;
  `blank_semantic_request_twin`: with the semantic record `observeArcs blank i` and the actual oracles
  (`observeArcs_realises`, `actualRotorOracle_correct`, `actualVisOracle_correct`), the emitted request is the only
  hypothesis. They restrict any request so emitted; they do not assert that one is emitted.

**A CERTIFIED twin.** The conclusion is a symbol field carrying a certificate, with the same stored record and the
same oracle answers as the actual return. Not claimed: that the twin is `lapIter i' σ₀'` for any start or index
(reachability); that any decision context is valid for it as an actual return; request existence; necessity on R;
residual elimination. The execution is unchanged — an additive proof layer, to which the reviewed `traceDX_det` and
`traceDX_events_lawful` apply as they are.
-/

namespace TurmiteLean.Parity

section Twin
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **The toggle hypothesis, derived from an emitted request.** The request's component at T_i is anchor-free in
the stage form: its cells are visited (the reviewed `traceDX_input_visited`, with `hov`) and lie off cells(Γ_i),
cells(Γ_{i+1}) and cells(Φ_i) (the reviewed `traceDX_input_certificate`, clauses of `ComponentCertificate.cells`;
`GammaCells σ₀ (i + 1)` and `AttachedCells σ₀ (i + 1)` are read at `lapSymbols (lapIter i σ₀)` through
`lapIter_succ'`). -/
theorem traceDX_input_stageAnchorFree (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    StageAnchorFree (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) req.entry := by
  have hC := (traceDX_input_certificate hR hb o ho ov a ctx c fuel req v hin).2
  intro w s hw
  obtain ⟨h0, h1, hA, _, _⟩ := hC.cells w s hw
  have hv := (traceDX_input_visited hR hb o ho ov hov a ctx c fuel req v hin w s hw).2
  refine ⟨hv, h0, ?_, ?_⟩
  · rw [← lapIter_succ']
    exact h1
  · rw [← lapIter_succ']
    exact hA

/-- **The twin has the stored record R.** The toggle of the request's component at T_i has, as its stored stage
record with the actual visited set, the record R itself. -/
theorem traceDX_input_twin_record (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    stageRecord (toggleComponent (lapIter i σ₀) req.entry) (visitedIter i σ₀ emptyVisited) = R := by
  have hK := traceDX_input_stageAnchorFree hR hb o ho ov hov a ctx c fuel req v hin
  rw [(certified_twin (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) (originIter i 0) (stageCertificate σ₀ hb i)
    req.entry hK).2.2.1, ← observeArcs_eq_stageRecord]
  exact hR.eq_observeArcs.symm

/-- **The twin has the same restricted rotor answers.** A correct rotor oracle at T_i answers, on its whole
domain, the rotors of the toggle of any component of the T_i tiling (the toggle keeps every rotor). -/
theorem twin_rotorOracle (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (p : LatticeHalfEdge) (x : {c : Cell // ¬ R.Material c}) :
    o x = rotorOf (toggleComponent (lapIter i σ₀) p x.val) := by
  rw [ho x, W_returnTime_symbols σ₀ hb i]
  exact (rotorOf_toggleOn (lapIter i σ₀) (OneArcOn (lapIter i σ₀) p) x.val).symm

/-- **The twin has the same restricted visitedness answers.** A correct visitedness oracle at T_i answers, on its
whole domain, the stage visited set V — the twin's visited set, which the toggle does not change. -/
theorem twin_visOracle {S : ObservableState} (hb : BlockAligned σ₀) (ov : {u : Cell // ¬ S.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i S ov) (u : {u : Cell // ¬ S.NDom u}) :
    ov u = visitedIter i σ₀ emptyVisited u.val := by
  rw [hov u, W_returnTime_visited σ₀ hb i]

/-- **The twin's certificate.** The toggle of an emitted request's component carries a certificate (origin label
`originIter i 0`, the actual visited set) whose label at every half-edge is the actual crossing parity plus the
membership indicator: the complement of the actual label at `req.entry`, the actual label off the component. -/
theorem traceDX_input_twin_certificate (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ∃ C' : Certificate (toggleComponent (lapIter i σ₀) req.entry) (visitedIter i σ₀ emptyVisited) (originIter i 0),
      (∀ q, C'.τ q = historyParity σ₀ hb i q + memInd (lapIter i σ₀) req.entry q) ∧
      C'.τ req.entry = historyParity σ₀ hb i req.entry + 1 ∧
      ∀ q, ¬ (tiling (lapIter i σ₀)).CurveConnected req.entry q → C'.τ q = historyParity σ₀ hb i q := by
  have hK := traceDX_input_stageAnchorFree hR hb o ho ov hov a ctx c fuel req v hin
  have hh : ∀ q, (stageCertificate σ₀ hb i).τ q = historyParity σ₀ hb i q := stageCertificate_eq_history σ₀ hb i
  obtain ⟨_, _, _, C', hall, hself, hoff⟩ := certified_twin (lapIter i σ₀) (visitedIter i σ₀ emptyVisited)
    (originIter i 0) (stageCertificate σ₀ hb i) req.entry hK
  refine ⟨C', fun q => ?_, ?_, fun q hq => ?_⟩
  · rw [hall q, hh q]
  · rw [hself, hh]
  · rw [hoff q hq, hh q]

/-- The odd-return form (`hi : i % 2 = 1`, its only use): the same twin certificate with the origin label 1 of the
operational layer's convention (`originIter_odd`, through `Certificate.castOrigin`). -/
theorem traceDX_input_twin_certificate_odd (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ∃ C' : Certificate (toggleComponent (lapIter i σ₀) req.entry) (visitedIter i σ₀ emptyVisited) 1,
      (∀ q, C'.τ q = historyParity σ₀ hb i q + memInd (lapIter i σ₀) req.entry q) ∧
      C'.τ req.entry = historyParity σ₀ hb i req.entry + 1 ∧
      ∀ q, ¬ (tiling (lapIter i σ₀)).CurveConnected req.entry q → C'.τ q = historyParity σ₀ hb i q := by
  obtain ⟨C', hall, hself, hoff⟩ := traceDX_input_twin_certificate hR hb o ho ov hov a ctx c fuel req v hin
  exact ⟨C'.castOrigin (originIter_odd i hi), hall, hself, hoff⟩

/-- **The recorded answer meets a label only under answer correctness.** With `ha : AnswerCorrect σ₀ hb i req v`
(its only use) the twin's label at `req.entry` is `v + 1`. Without `ha`, the supplied `v` (which is `a req`) need
not equal the actual label `historyParity σ₀ hb i req.entry`. -/
theorem traceDX_input_twin_answer (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (ha : AnswerCorrect σ₀ hb i req v) :
    ∃ C' : Certificate (toggleComponent (lapIter i σ₀) req.entry) (visitedIter i σ₀ emptyVisited) (originIter i 0),
      C'.τ req.entry = v + 1 := by
  obtain ⟨C', _, hself, _⟩ := traceDX_input_twin_certificate hR hb o ho ov hov a ctx c fuel req v hin
  have ha' : historyParity σ₀ hb i req.entry = v := ha
  exact ⟨C', by rw [hself, ha']⟩

/-- **The certified twin of an emitted request**, bundled: the toggle of the request's component at T_i has the
stored record R, the same restricted rotor and visitedness answers, and a certificate whose label at every
half-edge is the actual crossing parity plus the membership indicator (the complement at `req.entry`). A certified
twin, not an actual return: no reachability, context validity, request existence or necessity is claimed. -/
theorem traceDX_input_twin (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    stageRecord (toggleComponent (lapIter i σ₀) req.entry) (visitedIter i σ₀ emptyVisited) = R ∧
      (∀ x : {c : Cell // ¬ R.Material c}, o x = rotorOf (toggleComponent (lapIter i σ₀) req.entry x.val)) ∧
      (∀ u : {u : Cell // ¬ R.erase.NDom u}, ov u = visitedIter i σ₀ emptyVisited u.val) ∧
      ∃ C' : Certificate (toggleComponent (lapIter i σ₀) req.entry) (visitedIter i σ₀ emptyVisited) (originIter i 0),
        (∀ q, C'.τ q = historyParity σ₀ hb i q + memInd (lapIter i σ₀) req.entry q) ∧
        C'.τ req.entry = historyParity σ₀ hb i req.entry + 1 ∧
        ∀ q, ¬ (tiling (lapIter i σ₀)).CurveConnected req.entry q → C'.τ q = historyParity σ₀ hb i q :=
  ⟨traceDX_input_twin_record hR hb o ho ov hov a ctx c fuel req v hin, twin_rotorOracle hb o ho req.entry,
    twin_visOracle hb ov hov, traceDX_input_twin_certificate hR hb o ho ov hov a ctx c fuel req v hin⟩

end Twin

/-! ## The blank start -/

section Blank
variable {R : StoredArcState} {i : Nat}

/-- `traceDX_input_twin` at σ₀ := `blank`, hb := `blank_blockAligned`: the certified twin of any emitted request
of the blank trajectory, for an arbitrary realising record and correct oracles. -/
theorem blank_traceDX_input_twin (hR : RealisesArcs R blank i)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    stageRecord (toggleComponent (lapIter i blank) req.entry) (visitedIter i blank emptyVisited) = R ∧
      (∀ x : {c : Cell // ¬ R.Material c}, o x = rotorOf (toggleComponent (lapIter i blank) req.entry x.val)) ∧
      (∀ u : {u : Cell // ¬ R.erase.NDom u}, ov u = visitedIter i blank emptyVisited u.val) ∧
      ∃ C' : Certificate (toggleComponent (lapIter i blank) req.entry) (visitedIter i blank emptyVisited)
          (originIter i 0),
        (∀ q, C'.τ q = historyParity blank blank_blockAligned i q + memInd (lapIter i blank) req.entry q) ∧
        C'.τ req.entry = historyParity blank blank_blockAligned i req.entry + 1 ∧
        ∀ q, ¬ (tiling (lapIter i blank)).CurveConnected req.entry q →
          C'.τ q = historyParity blank blank_blockAligned i q :=
  traceDX_input_twin hR blank_blockAligned o ho ov hov a ctx c fuel req v hin

end Blank

/-- **The certified twin on the blank trajectory, with the semantic record and both actual oracles**: the emitted
request is the only hypothesis (`observeArcs_realises`, `actualRotorOracle_correct`, `actualVisOracle_correct`). It
restricts any request so emitted; it does not assert that one is emitted. -/
theorem blank_semantic_request_twin (i : Nat) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX (observeArcs blank i) (actualRotorOracle blank blank_blockAligned i (observeArcs blank i))
      (actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase) a ctx c fuel).input = some (req, v)) :
    stageRecord (toggleComponent (lapIter i blank) req.entry) (visitedIter i blank emptyVisited) = observeArcs blank i ∧
      (∀ x : {c : Cell // ¬ (observeArcs blank i).Material c},
        actualRotorOracle blank blank_blockAligned i (observeArcs blank i) x =
          rotorOf (toggleComponent (lapIter i blank) req.entry x.val)) ∧
      (∀ u : {u : Cell // ¬ (observeArcs blank i).erase.NDom u},
        actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase u =
          visitedIter i blank emptyVisited u.val) ∧
      ∃ C' : Certificate (toggleComponent (lapIter i blank) req.entry) (visitedIter i blank emptyVisited)
          (originIter i 0),
        (∀ q, C'.τ q = historyParity blank blank_blockAligned i q + memInd (lapIter i blank) req.entry q) ∧
        C'.τ req.entry = historyParity blank blank_blockAligned i req.entry + 1 ∧
        ∀ q, ¬ (tiling (lapIter i blank)).CurveConnected req.entry q →
          C'.τ q = historyParity blank blank_blockAligned i q :=
  blank_traceDX_input_twin (observeArcs_realises blank i) _
    (actualRotorOracle_correct blank blank_blockAligned i (observeArcs blank i)) _
    (actualVisOracle_correct blank blank_blockAligned i (observeArcs blank i).erase) a ctx c fuel req v hin

end TurmiteLean.Parity
