import TurmiteLean.Parity.SymmetricPair
import TurmiteLean.Parity.AxisZero
import TurmiteLean.Parity.CertifiedTwin

/-!
# Reflection-compatible changes and the actual returns

**Two actual returns with equal stored data.** Block-aligned, reflection-invariant starts σ₀ and σ₀' (possibly
different) at odd return indices i and j (possibly different), with equal visited sets
(`hV : visitedIter i σ₀ emptyVisited = visitedIter j σ₀' emptyVisited`), equal full rotor fields (`hrot`) and equal
complete stored records (`hrec`). Put δ q := historyParity σ₀ hb i q + historyParity σ₀' hb' j q, the difference of
the actual crossing-parity labels. Both starts and both absolute indices stay in every statement; neither process is
restarted at its current stage.

* `returns_delta_admissible`: δ is admissible for (lapIter i σ₀, visitedIter i σ₀ emptyVisited) — the reviewed
  `delta_admissible` with the two odd-return certificates, the second transported to the first visited set
  (`Certificate.castVisited` along hV.symm) and the record equality accordingly; both transports are derived from
  the supplied equalities.
* `returns_field`: lapIter j σ₀' = changedField (lapIter i σ₀) δ, the second stage field is exactly the changed first
  field (the reviewed `converse_field`; this identity needs only the equal rotor fields, at any two returns).
* `returns_delta_reflect`: δ is reflection-invariant (`historyParity_reflect` at both returns).
* `returns_delta_zero_of_meetsLine`: δ vanishes on every component meeting the mirror line. Off the origin component
  the reviewed `axis_zero` gives 0 at both returns; the origin component, which `axis_zero` excludes, is handled
  separately: both labels are 1 at odd returns (`Certificate.gamma_label`), so δ = 1 + 1 = 0.
* `actual_returns_classification` bundles these and `blank_returns_classification` is the same-blank-start
  specialisation. They are NECESSARY conditions on a pair of actual returns with equal stored data; nothing asserts
  that two distinct such returns exist (i = j is allowed, where δ = 0).

**An emitted request.** For a recorded input `hin : (traceDX R o ov a ctx c fuel).input = some (req, v)` at the
return T_i of a block-aligned, reflection-invariant σ₀ (a realising record `hR`, correct oracles `ho` and `hov`), the
hypotheses of the symmetric-pair construction are DERIVED from the reviewed request localisation and certified twin:
reflection invariance of `lapIter i σ₀` and `visitedIter i σ₀ emptyVisited` (`lapIter_reflect`,
`visitedIter_reflect`), `StageAnchorFree` (`traceDX_input_stageAnchorFree`), avoidance of the line
(`traceDX_input_certificate` with `notLine` at k = 0, `traceDX_input_not_meetsLine`) and hence distinctness
(`traceDX_input_pair_distinct`). `traceDX_input_symmetric_alternative_stage` (origin label `originIter i 0`) and
`traceDX_input_symmetric_alternative` (`hi : i % 2 = 1`, origin label 1) give the symmetric certified alternative:
the stored record R, the same restricted rotor and visitedness answers, a certificate with the actual visited set
whose labels are the actual crossing parities plus the paired change and are unchanged on every component meeting
the line, and a field different from the actual stage field. `traceDX_input_single_twin_not_reflInvariant` excludes
the single-component twin by symmetry; the blank and semantic-record specialisations follow. The recorded answer v
meets a label only in `traceDX_input_symmetric_answer`, under answer correctness (its hypothesis `ha`).

Not claimed: that a request is emitted (`hin` is a hypothesis); that the symmetric alternative or the twin is an
actual return of any start, occurs on R or admits a valid decision context; the reachability of any alternative;
necessity on R; residual elimination. No theorem identifies a constructed field with a stage field; the one
stage-field identity is `returns_field`, between the two GIVEN returns.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The visited-set transport -/

/-- Changing the visited-set parameter of a certificate along an equality. -/
def Certificate.castVisited {σ : SymbolField} {V : Cell → Bool} {o : Parity} (C : Certificate σ V o)
    {V' : Cell → Bool} (h : V = V') : Certificate σ V' o :=
  { C with unvisited_zero := fun x hx s => C.unvisited_zero x ((congrFun h x).trans hx) s }

theorem Certificate.castVisited_τ {σ : SymbolField} {V : Cell → Bool} {o : Parity} (C : Certificate σ V o)
    {V' : Cell → Bool} (h : V = V') : (C.castVisited h).τ = C.τ :=
  rfl

/-! ## Two reflection-invariant block-aligned starts at returns with equal stored data -/

/-- **The difference of two actual history labels is admissible** (odd returns i of σ₀ and j of σ₀', equal visited
sets, full rotor fields and stored records). The reviewed `delta_admissible` with the two odd-return certificates;
the second is transported to the first visited set (`Certificate.castVisited` along `hV.symm`) and the record
equality accordingly (`congrArg`) — both DERIVED from the supplied equalities. -/
theorem returns_delta_admissible (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1)
    (hV : visitedIter i σ₀ emptyVisited = visitedIter j σ₀' emptyVisited)
    (hrot : ∀ x, rotorOf (lapIter j σ₀' x) = rotorOf (lapIter i σ₀ x))
    (hrec : stageRecord (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) =
      stageRecord (lapIter j σ₀') (visitedIter j σ₀' emptyVisited)) :
    AdmissibleChange (lapIter i σ₀) (visitedIter i σ₀ emptyVisited)
      (fun q => historyParity σ₀ hb i q + historyParity σ₀' hb' j q) := by
  have hrec' : stageRecord (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) =
      stageRecord (lapIter j σ₀') (visitedIter i σ₀ emptyVisited) :=
    hrec.trans (congrArg (stageRecord (lapIter j σ₀')) hV.symm)
  have h := delta_admissible (oddCertificate σ₀ hb i hi) ((oddCertificate σ₀' hb' j hj).castVisited hV.symm) hrot
    hrec'
  have he : (fun q => (oddCertificate σ₀ hb i hi).τ q + ((oddCertificate σ₀' hb' j hj).castVisited hV.symm).τ q) =
      (fun q => historyParity σ₀ hb i q + historyParity σ₀' hb' j q) := by
    funext q
    show (oddCertificate σ₀ hb i hi).τ q + (oddCertificate σ₀' hb' j hj).τ q = _
    rw [oddCertificate_τ, oddCertificate_τ]
  exact Eq.mp (congrArg (AdmissibleChange (lapIter i σ₀) (visitedIter i σ₀ emptyVisited)) he) h

/-- **The second stage field is exactly the changed first field**, for ANY two returns i of σ₀ and j of σ₀' with
equal full rotor fields (the reviewed `converse_field` with the two stage certificates; no oddness, visited-set or
record hypothesis is needed for this identity). -/
theorem returns_field (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀') (i j : Nat)
    (hrot : ∀ x, rotorOf (lapIter j σ₀' x) = rotorOf (lapIter i σ₀ x)) :
    lapIter j σ₀' = changedField (lapIter i σ₀) (fun q => historyParity σ₀ hb i q + historyParity σ₀' hb' j q) := by
  have h := converse_field (stageCertificate σ₀ hb i) (stageCertificate σ₀' hb' j) hrot
  have he : (fun q => (stageCertificate σ₀ hb i).τ q + (stageCertificate σ₀' hb' j).τ q) =
      (fun q => historyParity σ₀ hb i q + historyParity σ₀' hb' j q) := by
    funext q
    rw [stageCertificate_eq_history σ₀ hb i q, stageCertificate_eq_history σ₀' hb' j q]
    rfl
  exact h.trans (congrArg (changedField (lapIter i σ₀)) he)

/-- **The difference is reflection-invariant** (the reviewed `historyParity_reflect` at both returns). -/
theorem returns_delta_reflect (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (hρ : ReflInvariant σ₀) (hρ' : ReflInvariant σ₀') (i j : Nat) (q : LatticeHalfEdge) :
    historyParity σ₀ hb i (reflectHalfEdge q) + historyParity σ₀' hb' j (reflectHalfEdge q) =
      historyParity σ₀ hb i q + historyParity σ₀' hb' j q := by
  rw [historyParity_reflect σ₀ hb hρ i q, historyParity_reflect σ₀' hb' hρ' j q]

/-- **The difference vanishes on every component meeting the mirror line** (odd returns, equal full rotor fields).
On the origin component both actual labels are 1 (`Certificate.gamma_label` of the two odd-return certificates; the
origin component of σ₀' is that of σ₀ through the equal tilings), so the difference is 1 + 1 = 0; off it, the
reviewed `axis_zero` gives 0 at both returns — the origin component is handled separately because `axis_zero`
excludes it (its label is 1 at an odd return, `origin_label_odd`). -/
theorem returns_delta_zero_of_meetsLine (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (hρ : ReflInvariant σ₀) (hρ' : ReflInvariant σ₀') (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1)
    (hrot : ∀ x, rotorOf (lapIter j σ₀' x) = rotorOf (lapIter i σ₀ x)) (q : LatticeHalfEdge)
    (hq : MeetsLine (tiling (lapIter i σ₀)) q) : historyParity σ₀ hb i q + historyParity σ₀' hb' j q = 0 := by
  have htil : tiling (lapIter j σ₀') = tiling (lapIter i σ₀) := tiling_eq_of_rotor hrot
  by_cases hg : OnGamma (lapIter i σ₀) q
  · have hg' : OnGamma (lapIter j σ₀') q := by
      rw [onGamma_eq_of_tiling htil]
      exact hg
    rw [← oddCertificate_τ σ₀ hb i hi q, ← oddCertificate_τ σ₀' hb' j hj q,
      (oddCertificate σ₀ hb i hi).gamma_label hg, (oddCertificate σ₀' hb' j hj).gamma_label hg', parity_double]
  · have hg' : ¬ OnGamma (lapIter j σ₀') q := by
      rw [onGamma_eq_of_tiling htil]
      exact hg
    have hq' : MeetsLine (tiling (lapIter j σ₀')) q := by
      rw [htil]
      exact hq
    rw [axis_zero σ₀ hb hρ i q hg hq, axis_zero σ₀' hb' hρ' j q hg' hq', parity_add_zero]

/-- **Necessary conditions on two actual returns with equal stored data.** For block-aligned, reflection-invariant
starts σ₀, σ₀' at odd returns i, j with equal visited sets, full rotor fields and stored records, the difference δ of
their actual history labels is admissible, the second stage field is the first changed by δ, δ is
reflection-invariant and vanishes on every component meeting the mirror line, and the second labels are the first
plus δ. A NECESSARY condition on such a pair; nothing asserts that such pairs exist, and nothing about the
reachability of any other alternative. -/
theorem actual_returns_classification (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (hρ : ReflInvariant σ₀) (hρ' : ReflInvariant σ₀') (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1)
    (hV : visitedIter i σ₀ emptyVisited = visitedIter j σ₀' emptyVisited)
    (hrot : ∀ x, rotorOf (lapIter j σ₀' x) = rotorOf (lapIter i σ₀ x))
    (hrec : stageRecord (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) =
      stageRecord (lapIter j σ₀') (visitedIter j σ₀' emptyVisited)) :
    AdmissibleChange (lapIter i σ₀) (visitedIter i σ₀ emptyVisited)
        (fun q => historyParity σ₀ hb i q + historyParity σ₀' hb' j q) ∧
      lapIter j σ₀' =
        changedField (lapIter i σ₀) (fun q => historyParity σ₀ hb i q + historyParity σ₀' hb' j q) ∧
      (∀ q, historyParity σ₀ hb i (reflectHalfEdge q) + historyParity σ₀' hb' j (reflectHalfEdge q) =
        historyParity σ₀ hb i q + historyParity σ₀' hb' j q) ∧
      (∀ q, MeetsLine (tiling (lapIter i σ₀)) q → historyParity σ₀ hb i q + historyParity σ₀' hb' j q = 0) ∧
      ∀ q, historyParity σ₀' hb' j q =
        historyParity σ₀ hb i q + (historyParity σ₀ hb i q + historyParity σ₀' hb' j q) :=
  ⟨returns_delta_admissible σ₀ σ₀' hb hb' i j hi hj hV hrot hrec, returns_field σ₀ σ₀' hb hb' i j hrot,
    returns_delta_reflect σ₀ σ₀' hb hb' hρ hρ' i j,
    returns_delta_zero_of_meetsLine σ₀ σ₀' hb hb' hρ hρ' i j hi hj hrot,
    fun _ => parity_add_cancel_left _ _⟩

/-- **The same-blank-start specialisation** (σ₀ = σ₀' = `blank`). A conditional statement: nothing here asserts that
two distinct odd returns i ≠ j with equal stored data exist (i = j is allowed, where the difference is 0). -/
theorem blank_returns_classification (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1)
    (hV : visitedIter i blank emptyVisited = visitedIter j blank emptyVisited)
    (hrot : ∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x))
    (hrec : stageRecord (lapIter i blank) (visitedIter i blank emptyVisited) =
      stageRecord (lapIter j blank) (visitedIter j blank emptyVisited)) :
    AdmissibleChange (lapIter i blank) (visitedIter i blank emptyVisited)
        (fun q => historyParity blank blank_blockAligned i q + historyParity blank blank_blockAligned j q) ∧
      lapIter j blank = changedField (lapIter i blank)
        (fun q => historyParity blank blank_blockAligned i q + historyParity blank blank_blockAligned j q) ∧
      (∀ q, historyParity blank blank_blockAligned i (reflectHalfEdge q) +
          historyParity blank blank_blockAligned j (reflectHalfEdge q) =
        historyParity blank blank_blockAligned i q + historyParity blank blank_blockAligned j q) ∧
      (∀ q, MeetsLine (tiling (lapIter i blank)) q →
        historyParity blank blank_blockAligned i q + historyParity blank blank_blockAligned j q = 0) ∧
      ∀ q, historyParity blank blank_blockAligned j q = historyParity blank blank_blockAligned i q +
        (historyParity blank blank_blockAligned i q + historyParity blank blank_blockAligned j q) :=
  actual_returns_classification blank blank blank_blockAligned blank_blockAligned blank_reflInvariant
    blank_reflInvariant i j hi hj hV hrot hrec

/-! ## An emitted request at a return of a reflection-invariant block-aligned start -/

/-- The emitted request's component at T_i does not meet the mirror line (the reviewed `traceDX_input_certificate`,
`notLine` at k = 0). -/
theorem traceDX_input_not_meetsLine {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ¬ MeetsLine (tiling (lapIter i σ₀)) req.entry :=
  (traceDX_input_certificate hR hb o ho ov a ctx c fuel req v hin).2.notLine 0 (Nat.zero_le 3)

/-- The emitted request's component is distinct from its raw mirror image (the geometric separation). -/
theorem traceDX_input_pair_distinct {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ¬ (tiling (lapIter i σ₀)).CurveConnected req.entry (reflectHalfEdge req.entry) :=
  not_connected_reflect_of_not_meetsLine _ _ (traceDX_input_not_meetsLine hR hb o ho ov a ctx c fuel req v hin)

/-- The paired change of an emitted request's component is admissible at T_i (σ₀ reflection-invariant). -/
theorem traceDX_input_pair_admissible {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    AdmissibleChange (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) (pairChange (lapIter i σ₀) req.entry) :=
  pairChange_admissible (lapIter_reflect i σ₀ hρ) (visitedIter_reflect i σ₀ emptyVisited hρ emptyVisited_reflInvariant)
    (traceDX_input_stageAnchorFree hR hb o ho ov hov a ctx c fuel req v hin)

/-- **The symmetric certified alternative of an emitted request, stage form** (origin label `originIter i 0`, no
oddness). σ₀ block-aligned and reflection-invariant, the request emitted (`hin`), the oracles correct: the item-3
hypotheses are derived — reflection invariance of the stage field and visited set (`lapIter_reflect`,
`visitedIter_reflect`), anchor-freeness (`traceDX_input_stageAnchorFree`), avoidance of the line
(`traceDX_input_certificate`, `notLine` at k = 0) and hence distinctness. The changed field is reflection-invariant,
has the stored record R and the same restricted rotor and visitedness answers, carries a certificate with the
actual visited set whose labels are the actual crossing parities plus the paired change — complemented on the
request's component and on its mirror, unchanged on every component meeting the line — and differs from the actual
stage field. A certified alternative: NOT claimed to be an actual return, and nothing asserts that a request is
emitted. -/
theorem traceDX_input_symmetric_alternative_stage {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}
    (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ReflInvariant (changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry)) ∧
      stageRecord (changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry))
        (visitedIter i σ₀ emptyVisited) = R ∧
      (∀ x : {c : Cell // ¬ R.Material c},
        o x = rotorOf (changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry) x.val)) ∧
      (∀ u : {u : Cell // ¬ R.erase.NDom u}, ov u = visitedIter i σ₀ emptyVisited u.val) ∧
      (∃ C' : Certificate (changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry))
          (visitedIter i σ₀ emptyVisited) (originIter i 0),
        (∀ q, C'.τ q = historyParity σ₀ hb i q + pairChange (lapIter i σ₀) req.entry q) ∧
        C'.τ req.entry = historyParity σ₀ hb i req.entry + 1 ∧
        C'.τ (reflectHalfEdge req.entry) = historyParity σ₀ hb i (reflectHalfEdge req.entry) + 1 ∧
        ∀ q, MeetsLine (tiling (lapIter i σ₀)) q → C'.τ q = historyParity σ₀ hb i q) ∧
      changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry) ≠ lapIter i σ₀ := by
  have hh : ∀ q, (stageCertificate σ₀ hb i).τ q = historyParity σ₀ hb i q := stageCertificate_eq_history σ₀ hb i
  obtain ⟨h1, _, _, h4, ⟨C', hC', h5, h6, _, h7⟩, h8⟩ :=
    symmetric_alternative_of_not_meetsLine (lapIter_reflect i σ₀ hρ)
      (visitedIter_reflect i σ₀ emptyVisited hρ emptyVisited_reflInvariant) (stageCertificate σ₀ hb i)
      (traceDX_input_stageAnchorFree hR hb o ho ov hov a ctx c fuel req v hin)
      (traceDX_input_not_meetsLine hR hb o ho ov a ctx c fuel req v hin)
  refine ⟨h1, ?_, fun x => ?_, twin_visOracle hb ov hov, ⟨C', fun q => ?_, ?_, ?_, fun q hq => ?_⟩, h8⟩
  · rw [h4, ← observeArcs_eq_stageRecord]
    exact hR.eq_observeArcs.symm
  · rw [ho x, W_returnTime_symbols σ₀ hb i]
    exact (rotorOf_changedField (lapIter i σ₀) _ x.val).symm
  · rw [hC' q, hh q]
  · rw [h5, hh]
  · rw [h6, hh]
  · rw [h7 q hq, hh q]

/-- **The symmetric certified alternative of an emitted request at an odd return** (`hi : i % 2 = 1`, its only use:
the origin label 1 of the operational layer's convention, `originIter_odd` through `Certificate.castOrigin`). -/
theorem traceDX_input_symmetric_alternative {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}
    (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ReflInvariant (changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry)) ∧
      stageRecord (changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry))
        (visitedIter i σ₀ emptyVisited) = R ∧
      (∀ x : {c : Cell // ¬ R.Material c},
        o x = rotorOf (changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry) x.val)) ∧
      (∀ u : {u : Cell // ¬ R.erase.NDom u}, ov u = visitedIter i σ₀ emptyVisited u.val) ∧
      (∃ C' : Certificate (changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry))
          (visitedIter i σ₀ emptyVisited) 1,
        (∀ q, C'.τ q = historyParity σ₀ hb i q + pairChange (lapIter i σ₀) req.entry q) ∧
        C'.τ req.entry = historyParity σ₀ hb i req.entry + 1 ∧
        C'.τ (reflectHalfEdge req.entry) = historyParity σ₀ hb i (reflectHalfEdge req.entry) + 1 ∧
        ∀ q, MeetsLine (tiling (lapIter i σ₀)) q → C'.τ q = historyParity σ₀ hb i q) ∧
      changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry) ≠ lapIter i σ₀ := by
  obtain ⟨h1, h2, h3, h4, ⟨C', h5⟩, h6⟩ :=
    traceDX_input_symmetric_alternative_stage hR hb hρ o ho ov hov a ctx c fuel req v hin
  exact ⟨h1, h2, h3, h4, ⟨C'.castOrigin (originIter_odd i hi), h5⟩, h6⟩

/-- **The single-component twin of an emitted request's component is not reflection-invariant** (any certificate of
the stage field serves as the base certificate; the stage certificate needs no oddness). An exclusion by symmetry:
nothing about returns, reachability or request existence. -/
theorem traceDX_input_single_twin_not_reflInvariant {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}
    (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ¬ ReflInvariant (toggleComponent (lapIter i σ₀) req.entry) :=
  toggleComponent_not_reflInvariant_of_not_meetsLine (lapIter_reflect i σ₀ hρ) (stageCertificate σ₀ hb i)
    (traceDX_input_stageAnchorFree hR hb o ho ov hov a ctx c fuel req v hin)
    (traceDX_input_not_meetsLine hR hb o ho ov a ctx c fuel req v hin)

/-- **The recorded answer meets a label only under answer correctness.** With `ha : AnswerCorrect σ₀ hb i req v`
(its only use in this module) the symmetric alternative's certificate — the one with the label formula of
`traceDX_input_symmetric_alternative` — has label `v + 1` at `req.entry`. Without `ha` the recorded `v` need not
equal the actual label. -/
theorem traceDX_input_symmetric_answer {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}
    (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (ha : AnswerCorrect σ₀ hb i req v) :
    ∃ C' : Certificate (changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry))
        (visitedIter i σ₀ emptyVisited) 1,
      (∀ q, C'.τ q = historyParity σ₀ hb i q + pairChange (lapIter i σ₀) req.entry q) ∧
        C'.τ req.entry = v + 1 := by
  obtain ⟨_, _, _, _, ⟨C', hall, hself, _⟩, _⟩ :=
    traceDX_input_symmetric_alternative hR hb hρ hi o ho ov hov a ctx c fuel req v hin
  have ha' : historyParity σ₀ hb i req.entry = v := ha
  exact ⟨C', hall, by rw [hself, ha']⟩

/-! ## The blank start -/

/-- `traceDX_input_symmetric_alternative` at σ₀ := `blank` (hb := `blank_blockAligned`, hρ := `blank_reflInvariant`),
for an arbitrary realising record and correct oracles: a restriction on any emitted request of the blank trajectory,
not an assertion that one is emitted. -/
theorem blank_traceDX_input_symmetric_alternative {R : StoredArcState} {i : Nat} (hR : RealisesArcs R blank i)
    (hi : i % 2 = 1) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (a : ParityRequest → Parity)
    (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ReflInvariant (changedField (lapIter i blank) (pairChange (lapIter i blank) req.entry)) ∧
      stageRecord (changedField (lapIter i blank) (pairChange (lapIter i blank) req.entry))
        (visitedIter i blank emptyVisited) = R ∧
      (∀ x : {c : Cell // ¬ R.Material c},
        o x = rotorOf (changedField (lapIter i blank) (pairChange (lapIter i blank) req.entry) x.val)) ∧
      (∀ u : {u : Cell // ¬ R.erase.NDom u}, ov u = visitedIter i blank emptyVisited u.val) ∧
      (∃ C' : Certificate (changedField (lapIter i blank) (pairChange (lapIter i blank) req.entry))
          (visitedIter i blank emptyVisited) 1,
        (∀ q, C'.τ q = historyParity blank blank_blockAligned i q + pairChange (lapIter i blank) req.entry q) ∧
        C'.τ req.entry = historyParity blank blank_blockAligned i req.entry + 1 ∧
        C'.τ (reflectHalfEdge req.entry) =
          historyParity blank blank_blockAligned i (reflectHalfEdge req.entry) + 1 ∧
        ∀ q, MeetsLine (tiling (lapIter i blank)) q → C'.τ q = historyParity blank blank_blockAligned i q) ∧
      changedField (lapIter i blank) (pairChange (lapIter i blank) req.entry) ≠ lapIter i blank :=
  traceDX_input_symmetric_alternative hR blank_blockAligned blank_reflInvariant hi o ho ov hov a ctx c fuel req v hin

/-- `traceDX_input_single_twin_not_reflInvariant` at σ₀ := `blank`. -/
theorem blank_traceDX_input_single_twin_not_reflInvariant {R : StoredArcState} {i : Nat}
    (hR : RealisesArcs R blank i) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (a : ParityRequest → Parity)
    (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ¬ ReflInvariant (toggleComponent (lapIter i blank) req.entry) :=
  traceDX_input_single_twin_not_reflInvariant hR blank_blockAligned blank_reflInvariant o ho ov hov a ctx c fuel req
    v hin

/-- **The symmetric certified alternative on the blank trajectory, with the semantic record and both actual
oracles** (`observeArcs_realises`, `actualRotorOracle_correct`, `actualVisOracle_correct`): besides oddness, the
emitted request is the only hypothesis. It restricts any request so emitted; it does not assert that one is
emitted, and the alternative is not claimed to be a return. -/
theorem blank_semantic_request_symmetric_alternative (i : Nat) (hi : i % 2 = 1) (a : ParityRequest → Parity)
    (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX (observeArcs blank i) (actualRotorOracle blank blank_blockAligned i (observeArcs blank i))
      (actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase) a ctx c fuel).input = some (req, v)) :
    ReflInvariant (changedField (lapIter i blank) (pairChange (lapIter i blank) req.entry)) ∧
      stageRecord (changedField (lapIter i blank) (pairChange (lapIter i blank) req.entry))
        (visitedIter i blank emptyVisited) = observeArcs blank i ∧
      (∀ x : {c : Cell // ¬ (observeArcs blank i).Material c},
        actualRotorOracle blank blank_blockAligned i (observeArcs blank i) x =
          rotorOf (changedField (lapIter i blank) (pairChange (lapIter i blank) req.entry) x.val)) ∧
      (∀ u : {u : Cell // ¬ (observeArcs blank i).erase.NDom u},
        actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase u =
          visitedIter i blank emptyVisited u.val) ∧
      (∃ C' : Certificate (changedField (lapIter i blank) (pairChange (lapIter i blank) req.entry))
          (visitedIter i blank emptyVisited) 1,
        (∀ q, C'.τ q = historyParity blank blank_blockAligned i q + pairChange (lapIter i blank) req.entry q) ∧
        C'.τ req.entry = historyParity blank blank_blockAligned i req.entry + 1 ∧
        C'.τ (reflectHalfEdge req.entry) =
          historyParity blank blank_blockAligned i (reflectHalfEdge req.entry) + 1 ∧
        ∀ q, MeetsLine (tiling (lapIter i blank)) q → C'.τ q = historyParity blank blank_blockAligned i q) ∧
      changedField (lapIter i blank) (pairChange (lapIter i blank) req.entry) ≠ lapIter i blank :=
  blank_traceDX_input_symmetric_alternative (observeArcs_realises blank i) hi _
    (actualRotorOracle_correct blank blank_blockAligned i (observeArcs blank i)) _
    (actualVisOracle_correct blank blank_blockAligned i (observeArcs blank i).erase) a ctx c fuel req v hin

end TurmiteLean.Parity
