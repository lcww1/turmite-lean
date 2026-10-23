import TurmiteLean.Parity.AdaptedFold

/-!
# Provenance, request distinctness, actual-history soundness and conditional completeness of the adapted
finite fold

All statements are the reviewed `CompletionFoldD`/`CompletionProvenanceD` results INSTANTIATED at the new
record R′ with the re-entry adapters (`adaptedFoldDX`), at the ORIGINAL start σ₀ and the ABSOLUTE return
index i+2; no reviewed statement is changed.

* **Cache provenance** (`adaptedFold_prov`, `adaptedFoldFromEmpty_prov`): every final-cache entry and every
  cache-hit value has a finite `ProvDX` derivation; a hit at receipt position j is explained by initial entries
  or receipts STRICTLY before j (`adaptedReceipt_hit_earlier`, the prefix bound); core, E, D and external-input
  roots are the distinct constructors of `ProvDX`; a D root retains its recorded state, its `AxisEnd` witness
  and the label ZERO (`adaptedReceipt_axis_root`, `adaptedReceipt_axis_prov`); external answers remain explicit
  input roots (`adaptedReceipt_input_root`); insertions are restricted to recorded keys
  (`adaptedFold_entries_observed`); from the empty cache no derivation has an initial root (`ProvDXE`) — and
  nothing attaches semantic soundness to an arbitrary supplied label: a label is correct only under the
  separately stated `AnswersCorrectOn` premise.
* **Request distinctness at T_{i+2}** (`adaptedFold_requests_distinct`, `_entries`): requests at distinct receipt
  positions concern distinct components of the T_{i+2} tiling, under the WEAKER hypotheses only — realisation
  of the original record and correctness of the original rotor oracle at i, realisation of the new record at
  i+2; no answer correctness, no visitedness correctness, no oddness. Scoped to one fold at one fixed return;
  mirror-pair compression and cross-stage sharing are deferred.
* **Actual-history soundness at i+2** (`adaptedReceipts_sound`, `adaptedProv_history`,
  `adaptedFold_values_sound`, `adaptedFold_decisions_correct`, `adaptedFoldFromEmpty_decisions_correct`,
  `adaptedFold_axis_history`, `adaptedFold_axis_decision`): with valid supplied contexts at i+2, a cache sound
  AT i+2 (never transferred from i) and `AnswersCorrectOn` scoped to the requests the fold actually emits,
  every receipt's incoming and outgoing caches are sound at i+2, the final cache is sound with entry keys,
  every returned raw label is `historyParity σ₀ hb (i + 2)` of its context's start, and every resolved
  decision uses `kind.bitOf` exactly once.
* **Conditional completeness** (`adaptedFold_complete`, `adaptedFold_complete_correct`): under the precise
  per-item period premise at T_{i+2}, every receipt receives a value and its decision is correct; without it,
  exhaustion stays explicit. The completion flag `adaptedFoldComplete` checks RETURNED-VALUE availability of
  every receipt (`adaptedFoldComplete_iff`): an exhausted receipt makes it false
  (`adaptedFoldComplete_false_of_exhausted`); a processed constructor or one closed trace certifies nothing.
* **Timestamps** (`adaptedReceipt_timestamps`): every receipt's logical answers are T_{i+2} values and its
  underlying answers T_i values that are also T_{i+2} values.
* **Authentic hand-off corollaries** (`handoff_adaptedFold_sound`, `handoff_adaptedFold_complete_correct`): the
  handed state's realisation and adapter correctness are derived through `handoff_actual`, retaining the full
  upstream premises; nothing is assumed about the hand-off.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Provenance -/

section Provenance
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (a : ParityRequest → Parity)

/-- **Provenance of the adapted fold**: every final-cache entry has a derivation below the receipt count, and
every cache-hit value at position j a derivation below j (initial entries or strictly earlier receipts). -/
theorem adaptedFold_prov (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (∀ p ∈ (adaptedFoldDX R o ov R' a items c).2.1.entries,
      ProvDX c (adaptedFoldDX R o ov R' a items c).1 (adaptedFoldDX R o ov R' a items c).1.length p.1 p.2) ∧
    (∀ (j : Nat) (rc : ReceiptDX), (adaptedFoldDX R o ov R' a items c).1[j]? = some rc →
      ∀ (e' : LatticeHalfEdge) (v : Parity), rc.result.raw.outcome = .cacheHit e' v →
        ProvDX c (adaptedFoldDX R o ov R' a items c).1 j e' v) :=
  foldDX_prov R' _ _ a items c

/-- **Empty-cache provenance**: no initial root; every label derives from a core anchor, E, D or a recorded
input through strictly earlier dependencies. -/
theorem adaptedFoldFromEmpty_prov (items : List (DecisionContext × Nat)) :
    (∀ p ∈ (adaptedFoldDXFromEmpty R o ov R' a items).2.1.entries,
      ProvDXE (adaptedFoldDXFromEmpty R o ov R' a items).1 (adaptedFoldDXFromEmpty R o ov R' a items).1.length p.1 p.2) ∧
    (∀ (j : Nat) (rc : ReceiptDX), (adaptedFoldDXFromEmpty R o ov R' a items).1[j]? = some rc →
      ∀ (e' : LatticeHalfEdge) (v : Parity), rc.result.raw.outcome = .cacheHit e' v →
        ProvDXE (adaptedFoldDXFromEmpty R o ov R' a items).1 j e' v) :=
  foldDXFromEmpty_prov R' _ _ a items

/-- **A cache hit is explained by initial entries or strictly earlier receipts** (prefix bound j). -/
theorem adaptedReceipt_hit_earlier (items : List (DecisionContext × Nat)) (c : CurveCache) (j : Nat) (rc : ReceiptDX)
    (hj : (adaptedFoldDX R o ov R' a items c).1[j]? = some rc) (e' : LatticeHalfEdge) (v : Parity)
    (hhit : rc.result.raw.outcome = .cacheHit e' v) : ProvDX c (adaptedFoldDX R o ov R' a items c).1 j e' v :=
  (adaptedFold_prov R o ov R' a items c).2 j rc hj e' v hhit

/-- **External answers remain explicit input roots**: a recorded input at receipt j explains every key of its
recorded path at bound j+1, as an `input` root — never as an anchor value. -/
theorem adaptedReceipt_input_root (items : List (DecisionContext × Nat)) (c : CurveCache) (j : Nat) (rc : ReceiptDX)
    (hj : (adaptedFoldDX R o ov R' a items c).1[j]? = some rc) (req : ParityRequest) (v : Parity)
    (hin : rc.result.input = some (req, v)) (k : LatticeHalfEdge) (hk : k ∈ req.path) :
    ProvDX c (adaptedFoldDX R o ov R' a items c).1 (j + 1) k v :=
  ProvDX.input (j := j) (by omega) hj hin hk

/-- **A D root retains its recorded state, its endpoint witness and the label zero**: no input, value 0, the
D state a directed state within the budget carrying the local witness in the adapted rotor field. -/
theorem adaptedReceipt_axis_root (items : List (DecisionContext × Nat)) (c : CurveCache) (j : Nat) (rc : ReceiptDX)
    (hj : (adaptedFoldDX R o ov R' a items c).1[j]? = some rc) (e' : LatticeHalfEdge) (w : AxisEnd)
    (hout : rc.result.raw.outcome = .foundAxis e' w) :
    rc.result.input = none ∧ rc.result.value = some 0 ∧
      ∃ n, n ≤ rc.fuel ∧ (lookupTiling R' (rotorAdapter R o R')).curveGraph.power n (normalise R' (rotorAdapter R o R') rc.ctx.start) = e' ∧
        AxisWitness R' (rotorAdapter R o R') e' w :=
  receiptDX_axis_root R' _ _ a items c j rc hj e' w hout

/-- The D root derives the label ZERO for every key of the recorded path. -/
theorem adaptedReceipt_axis_prov (items : List (DecisionContext × Nat)) (c : CurveCache) (j : Nat) (rc : ReceiptDX)
    (hj : (adaptedFoldDX R o ov R' a items c).1[j]? = some rc) (e' : LatticeHalfEdge) (w : AxisEnd)
    (hout : rc.result.raw.outcome = .foundAxis e' w) (k : LatticeHalfEdge) (hk : k ∈ rc.result.raw.path) :
    ProvDX c (adaptedFoldDX R o ov R' a items c).1 (j + 1) k 0 :=
  ProvDX.axis (j := j) (by omega) hj hk hout

/-- **Insertions are restricted to recorded keys.** -/
theorem adaptedFold_entries_observed (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ p ∈ (adaptedFoldDX R o ov R' a items c).2.1.entries,
      p ∈ c.entries ∨ ∃ rc ∈ (adaptedFoldDX R o ov R' a items c).1, p.1 ∈ rc.result.raw.path ∧ rc.result.value = some p.2 :=
  foldDX_entries_observed R' _ _ a items c

/-- **The completion flag checks returned-value availability** of every receipt — nothing else. -/
noncomputable def adaptedFoldComplete (items : List (DecisionContext × Nat)) (c : CurveCache) : Bool :=
  (adaptedFoldDX R o ov R' a items c).1.all (fun rc => rc.result.value.isSome)

theorem adaptedFoldComplete_iff (items : List (DecisionContext × Nat)) (c : CurveCache) :
    adaptedFoldComplete R o ov R' a items c = true ↔ ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, ∃ v, rc.result.value = some v := by
  unfold adaptedFoldComplete
  rw [List.all_eq_true]
  constructor
  · intro h rc hrc
    exact Option.isSome_iff_exists.mp (h rc hrc)
  · intro h rc hrc
    exact Option.isSome_iff_exists.mpr (h rc hrc)

/-- An exhausted receipt makes the flag false: exhaustion stays explicit. -/
theorem adaptedFoldComplete_false_of_exhausted (items : List (DecisionContext × Nat)) (c : CurveCache) (rc : ReceiptDX)
    (h : rc ∈ (adaptedFoldDX R o ov R' a items c).1) (e : LatticeHalfEdge) (s : Nat)
    (hex : rc.result.raw.outcome = .exhausted e s) : adaptedFoldComplete R o ov R' a items c = false := by
  cases hflag : adaptedFoldComplete R o ov R' a items c with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨v, hv⟩ := (adaptedFoldComplete_iff R o ov R' a items c).mp hflag rc h
    rw [(adaptedFold_exhaustion_explicit R o ov R' a items c rc h e s hex).2.1] at hv
    cases hv

end Provenance

/-! ## At the actual return T_{i+2} -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Distinct request positions refer to distinct components at T_{i+2}** — the weaker hypotheses only: no
answer correctness, no visitedness correctness, no oddness. -/
theorem adaptedFold_requests_distinct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache) (j j' : Nat) (hjj : j < j')
    (rc rc' : ReceiptDX) (hj : (adaptedFoldDX R o ov R' a items c).1[j]? = some rc)
    (hj' : (adaptedFoldDX R o ov R' a items c).1[j']? = some rc') (req req' : ParityRequest) (v v' : Parity)
    (hin : rc.result.input = some (req, v)) (hin' : rc'.result.input = some (req', v')) :
    ¬ (tiling (lapIter (i + 2) σ₀)).CurveConnected req.entry req'.entry :=
  foldDX_requests_distinct hR' hb _ (rotorAdapter_correct hR hb o ho R') _ a items c j j' hjj rc rc' hj hj' req req' v v' hin hin'

theorem adaptedFold_requests_distinct_entries (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache) (j j' : Nat) (hjj : j < j')
    (rc rc' : ReceiptDX) (hj : (adaptedFoldDX R o ov R' a items c).1[j]? = some rc)
    (hj' : (adaptedFoldDX R o ov R' a items c).1[j']? = some rc') (req req' : ParityRequest) (v v' : Parity)
    (hin : rc.result.input = some (req, v)) (hin' : rc'.result.input = some (req', v')) : req.entry ≠ req'.entry :=
  foldDX_requests_distinct_entries hR' hb _ (rotorAdapter_correct hR hb o ho R') _ a items c j j' hjj rc rc' hj hj' req req' v v' hin hin'

/-- Every emitted request concerns a component not meeting the mirror line at T_{i+2}. -/
theorem adaptedFold_requests_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, ∀ (req : ParityRequest) (v : Parity), rc.result.input = some (req, v) →
      ¬ MeetsLine (tiling (lapIter (i + 2) σ₀)) rc.ctx.start ∧ ¬ MeetsLine (tiling (lapIter (i + 2) σ₀)) req.entry :=
  foldDX_requests_not_meetsLine hR' hb _ (rotorAdapter_correct hR hb o ho R') _ a items c

theorem adaptedFold_scheduled_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ req ∈ ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1, ¬ MeetsLine (tiling (lapIter (i + 2) σ₀)) req.entry :=
  foldDX_scheduled_not_meetsLine hR' hb _ (rotorAdapter_correct hR hb o ho R') _ a items c

theorem adaptedFold_meetsLine_no_request (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1,
      (∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise R' (rotorAdapter R o R') rc.ctx.start), L.length ≤ rc.fuel) →
      MeetsLine (tiling (lapIter (i + 2) σ₀)) rc.ctx.start → rc.result.input = none ∧ ∃ v, rc.result.value = some v :=
  foldDX_meetsLine_no_request hR' hb _ (rotorAdapter_correct hR hb o ho R') _ a items c

/-- **Every receipt's timestamps**: its logical answers are T_{i+2} values; its underlying answers are T_i
values that are also T_{i+2} values. -/
theorem adaptedReceipt_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc (h : rc ∈ (adaptedFoldDX R o ov R' a items c).1),
      (∀ q ∈ rc.result.transcript,
        (∃ x r, q = .rotor x r ∧ ¬ R'.Material x ∧ r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
        (∃ u b, q = .vis u b ∧ ¬ R'.erase.NDom u ∧ b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u)) ∧
      (∀ q ∈ underlyingList R o ov R' rc.result.transcript (adaptedReceipt_transcript_lawful R o ov R' a items c rc h),
        (∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
        (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
          v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
          v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u)) := by
  intro rc h
  exact ⟨logicalAnswer_timestamps hR hb o ho ov hov R' _ _ (adaptedReceipt_answers R o ov R' a items c rc h),
    underlyingList_timestamps hR hb o ho ov hov R' _ _⟩

/-! ### Soundness at i+2 -/

/-- **Every receipt's incoming and outgoing caches are sound at i+2, the final cache is sound with entry keys,
every returned label is the actual crossing parity at i+2 and every decision uses `kind.bitOf` once** — with
valid contexts at i+2, a cache sound AT i+2 and `AnswersCorrectOn` on the requests actually emitted. -/
theorem adaptedReceipts_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1)
    (ha : AnswersCorrectOn σ₀ hb (i + 2) a (ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1))
    (hc : CurveCache.Sound σ₀ hb (i + 2) c) (hk : c.KeysEntry) :
    (∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1,
      CurveCache.Sound σ₀ hb (i + 2) rc.cacheBefore ∧ rc.cacheBefore.KeysEntry ∧ ValidContext σ₀ (i + 2) rc.ctx ∧
      CurveCache.Sound σ₀ hb (i + 2) rc.result.cache ∧
      ∀ v, rc.result.value = some v →
        historyParity σ₀ hb (i + 2) rc.ctx.start = v ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v) ∧
    CurveCache.Sound σ₀ hb (i + 2) (adaptedFoldDX R o ov R' a items c).2.1 ∧
    (adaptedFoldDX R o ov R' a items c).2.1.KeysEntry :=
  receiptsDX_sound hR' hb (by omega) hρ _ (rotorAdapter_correct hR hb o ho R') _ (visAdapter_correct hR hb ov hov R')
    a items c hvalid ha hc hk

/-- Every derived label is the actual crossing parity of its key at i+2. -/
theorem adaptedProv_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1)
    (ha : AnswersCorrectOn σ₀ hb (i + 2) a (ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1))
    (hc : CurveCache.Sound σ₀ hb (i + 2) c) (hk : c.KeysEntry) {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvDX c (adaptedFoldDX R o ov R' a items c).1 b k v) : historyParity σ₀ hb (i + 2) k = v :=
  provDX_history hR' hb (by omega) hρ _ (rotorAdapter_correct hR hb o ho R') _ (visAdapter_correct hR hb ov hov R')
    a items c hvalid ha hc hk h

/-- Every returned raw label is the corresponding `historyParity` at i+2. -/
theorem adaptedFold_values_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1)
    (ha : AnswersCorrectOn σ₀ hb (i + 2) a (ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1))
    (hc : CurveCache.Sound σ₀ hb (i + 2) c) (hk : c.KeysEntry) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, ∀ v, rc.result.value = some v → historyParity σ₀ hb (i + 2) rc.ctx.start = v := by
  intro rc h v hv
  exact (((adaptedReceipts_sound hR hb hi hρ o ho ov hov R' hR' a items c hvalid ha hc hk).1 rc h).2.2.2.2 v hv).1

/-- **Decision correctness**: `kind.bitOf` of the returned label, exactly once. -/
theorem adaptedFold_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1)
    (ha : AnswersCorrectOn σ₀ hb (i + 2) a (ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1))
    (hc : CurveCache.Sound σ₀ hb (i + 2) c) (hk : c.KeysEntry) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v :=
  foldDX_decisions_correct hR' hb (by omega) hρ _ (rotorAdapter_correct hR hb o ho R') _ (visAdapter_correct hR hb ov hov R')
    a items c hvalid ha hc hk

/-- Empty-cache corollary: no soundness of an initial cache is assumed. -/
theorem adaptedFoldFromEmpty_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1)
    (ha : AnswersCorrectOn σ₀ hb (i + 2) a (ReceiptDX.requests (adaptedFoldDXFromEmpty R o ov R' a items).1)) :
    ∀ rc ∈ (adaptedFoldDXFromEmpty R o ov R' a items).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v :=
  foldDXFromEmpty_decisions_correct hR' hb (by omega) hρ _ (rotorAdapter_correct hR hb o ho R') _
    (visAdapter_correct hR hb ov hov R') a items hvalid ha

/-- **D's label from the axis theorem alone**: no answer correctness, no cache premise, no oddness. -/
theorem adaptedFold_axis_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, ∀ (e' : LatticeHalfEdge) (w : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' w →
      historyParity σ₀ hb (i + 2) rc.ctx.start = 0 ∧ rc.result.value = some 0 :=
  foldDX_axis_history hR' hb hρ _ (rotorAdapter_correct hR hb o ho R') _ a items c hvalid

theorem adaptedFold_axis_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, ∀ (e' : LatticeHalfEdge) (w : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' w →
      rc.result.value = some 0 ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf 0 :=
  foldDX_axis_decision hR' hb (by omega) hρ _ (rotorAdapter_correct hR hb o ho R') _ a items c hvalid

/-! ### Conditional completeness -/

/-- **Completeness** under the precise per-item period premise at T_{i+2}: every receipt receives a value. -/
theorem adaptedFold_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise R' (rotorAdapter R o R') x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, ∃ v, rc.result.value = some v :=
  foldDX_complete hR' hb _ (rotorAdapter_correct hR hb o ho R') _ a items c hbudget

/-- The completion flag is set under the budget premise. -/
theorem adaptedFoldComplete_of_budget (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise R' (rotorAdapter R o R') x.1.start), L.length ≤ x.2) :
    adaptedFoldComplete R o ov R' a items c = true :=
  (adaptedFoldComplete_iff R o ov R' a items c).mpr (adaptedFold_complete hR hb o ho ov R' hR' a items c hbudget)

/-- **Completion with correctness**: every receipt receives a value and its decision is correct. -/
theorem adaptedFold_complete_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1)
    (ha : AnswersCorrectOn σ₀ hb (i + 2) a (ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1))
    (hc : CurveCache.Sound σ₀ hb (i + 2) c) (hk : c.KeysEntry)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise R' (rotorAdapter R o R') x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, ∃ v, rc.result.value = some v ∧
      decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v :=
  foldDX_complete_correct hR' hb (by omega) hρ _ (rotorAdapter_correct hR hb o ho R') _ (visAdapter_correct hR hb ov hov R')
    a items c hvalid ha hc hk hbudget

end Actual

/-! ## Authentic hand-off corollaries -/

section Handoff
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **The adapted fold at the handed state is sound at i+2**: the handed state's realisation and adapter
correctness are derived through `handoff_actual`, the full upstream premises retained. -/
theorem handoff_adaptedFold_sound {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
        ∀ (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache),
          (∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) →
          AnswersCorrectOn σ₀ hb (i + 2) a (ReceiptDX.requests (adaptedFoldDX R o ov (handoff R D P hok o ov).state a items c).1) →
          CurveCache.Sound σ₀ hb (i + 2) c → c.KeysEntry →
            (∀ rc ∈ (adaptedFoldDX R o ov (handoff R D P hok o ov).state a items c).1, ∀ v, rc.result.value = some v →
              historyParity σ₀ hb (i + 2) rc.ctx.start = v ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v) ∧
            CurveCache.Sound σ₀ hb (i + 2) (adaptedFoldDX R o ov (handoff R D P hok o ov).state a items c).2.1 ∧
            (adaptedFoldDX R o ov (handoff R D P hok o ov).state a items c).2.1.KeysEntry := by
  obtain ⟨P, hok, hout, hreal, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  refine ⟨P, hok, hout, fun a items c hvalid ha hc hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := adaptedReceipts_sound hR hb hi hρ o ho ov hov _ hreal a items c hvalid ha hc hk
  exact ⟨fun rc hrc v hv => (h1 rc hrc).2.2.2.2 v hv, h2, h3⟩

/-- **Completion with correctness at the handed state**, under the per-item period premise at T_{i+2}. -/
theorem handoff_adaptedFold_complete_correct {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
        ∀ (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache),
          (∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) →
          AnswersCorrectOn σ₀ hb (i + 2) a (ReceiptDX.requests (adaptedFoldDX R o ov (handoff R D P hok o ov).state a items c).1) →
          CurveCache.Sound σ₀ hb (i + 2) c → c.KeysEntry →
          (∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀))
            (normalise (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor x.1.start), L.length ≤ x.2) →
            ∀ rc ∈ (adaptedFoldDX R o ov (handoff R D P hok o ov).state a items c).1, ∃ v, rc.result.value = some v ∧
              decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v := by
  obtain ⟨P, hok, hout, hreal, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  exact ⟨P, hok, hout, fun a items c hvalid ha hc hk hbud =>
    adaptedFold_complete_correct hR hb hi hρ o ho ov hov _ hreal a items c hvalid ha hc hk hbud⟩

end Handoff

end TurmiteLean.Parity
