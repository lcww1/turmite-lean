import TurmiteLean.Parity.MirrorPartition

/-!
# Certified mirror-orbit compression of the D-aware finite parity-input vector

**Compression and expansion.** `compress sched vec` reads a full D vector at the representatives;
`expand sched w` assigns every original position its orbit coordinate. Round trips: compression after
expansion recovers every compressed vector (`compress_expand`, unconditionally, from the proved indexing);
expansion after compression recovers a full vector exactly when it is constant on the recognised classes
(`ClassConstant`: every coordinate equals its representative's — `expand_compress`); the second identity is
NOT claimed for arbitrary full vectors (`classConstant_of_expand_compress` is the converse).

**Compatibility with actual history.** `sameOrbit_label`: half-edges in one orbit carry equal actual
crossing parities at every return (equal components through `history_constant_on_curve`, mirror images
through the existing `mirror_label_eq_entry`; no odd return). Hence every actual-history-correct D vector
is constant on the classes (`classConstant_of_vecCorrect`), and the COMPRESSED correctness predicate
`CompCorrect` — each coordinate is the actual parity at its representative's entry, stated in terms of
actual history, never of the desired decisions — suffices for the expanded vector's `VecCorrect` premise
(`vecCorrect_of_compCorrect`); conversely compression of a correct vector is compressed-correct.

**Integration with the unchanged D fold.** `compressedFold` feeds the expanded vector into the unchanged
vector interface; a compatible full vector and its compression produce exactly the same completed execution —
receipts with their D witnesses, paths, supplied labels, cache and transcript (`compressedFold_eq_full`).
Decision correctness, conditional completeness and explicit exhaustion lift (`compressed_decisions_correct`,
`compressed_complete`, `compressed_complete_correct`, `compressed_exhaustion_explicit`); D's zero label is
preserved independently of compressed-vector correctness (`compressed_axis_history`,
`compressed_axis_decision`); each external-input provenance root is related to its compressed coordinate and
representative (`compressed_input_root_coordinate`), and paired requests carry one coordinate
(`compressed_paired_inputs`). The number of supplied coordinates (`cdim`) and the number of request events
(the schedule length) are distinct (`compressed_requests`): the unchanged fold may still emit two request
events carrying the same compressed coordinate; nothing claims fewer requests, queries, trace steps or work.

**Preparation and footprint determinism.** The partition is a function of the request list alone
(`partition_det`); the schedule itself is determined by the record, the contexts, the budgets and the
answers recorded while constructing it — the PREPARATION footprint `prepFootprint`, the events of the
empty-cache dummy fold, whose parity inputs carry no information (`foldDX_input_value`): agreement of a
second oracle pair on its query events gives the same schedule (`scheduleD_det`) and hence the same layout.
Only then are dependent vector indices identified, by an explicit transport `transportVec` through
`Fin.cast` along the schedule equality (`transport_expand_decode`). For a supplied fixed layout, the
interface's finite-footprint determinism is the unchanged fold's (`fixedFold_det`); the two footprints
combine in `compressedFold_footprint_det`. Nothing describes the schedule's construction as a free
preliminary pass, and arbitrary-oracle operational results stay separate from actual-history soundness.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Compression and expansion -/

/-- Compression: read the full vector at the representatives. -/
noncomputable def compress (sched : List ParityRequest) (vec : Fin sched.length → Parity) : Fin (cdim sched) → Parity :=
  fun k => vec (repFin sched k)

/-- Expansion: assign every position its orbit coordinate. -/
noncomputable def expand (sched : List ParityRequest) (w : Fin (cdim sched) → Parity) : Fin sched.length → Parity :=
  fun a => w (coord sched a)

/-- A full vector constant on the recognised classes: every coordinate equals its representative's. -/
def ClassConstant (sched : List ParityRequest) (vec : Fin sched.length → Parity) : Prop :=
  ∀ a, vec a = vec (repPos sched a)

/-- **Compression after expansion recovers every compressed vector.** -/
theorem compress_expand (sched : List ParityRequest) (w : Fin (cdim sched) → Parity) :
    compress sched (expand sched w) = w := by
  funext k
  show w (coord sched (repFin sched k)) = w k
  rw [coord_repFin]

/-- **Expansion after compression recovers a full vector constant on the classes.** -/
theorem expand_compress (sched : List ParityRequest) (vec : Fin sched.length → Parity) (h : ClassConstant sched vec) :
    expand sched (compress sched vec) = vec := by
  funext a
  show vec (repFin sched (coord sched a)) = vec a
  rw [repFin_coord]
  exact (h a).symm

/-- The converse: a full vector recovered by its compression is constant on the classes — the second
identity holds for no other full vector. -/
theorem classConstant_of_expand_compress (sched : List ParityRequest) (vec : Fin sched.length → Parity)
    (h : expand sched (compress sched vec) = vec) : ClassConstant sched vec := by
  intro a
  have h1 := congrFun h a
  have h2 := congrFun h (repPos sched a)
  show vec a = vec (repPos sched a)
  rw [← h1, ← h2]
  show vec (repFin sched (coord sched a)) = vec (repFin sched (coord sched (repPos sched a)))
  rw [coord_repPos]

/-- Every expanded vector is constant on the classes. -/
theorem classConstant_expand (sched : List ParityRequest) (w : Fin (cdim sched) → Parity) :
    ClassConstant sched (expand sched w) := by
  intro a
  show w (coord sched a) = w (coord sched (repPos sched a))
  rw [coord_repPos]

/-! ## Compatibility with actual history -/

/-- Equal actual crossing parities along one component, at every return (no odd return). -/
theorem historyParity_eq_of_connected (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) {p q : LatticeHalfEdge}
    (h : (tiling (lapIter i σ₀)).CurveConnected p q) : historyParity σ₀ hb i p = historyParity σ₀ hb i q := by
  apply Fin.ext
  exact history_constant_on_curve σ₀ hb i h

/-- **Half-edges in one orbit carry equal actual crossing parities** at every return of a block-aligned
reflection-invariant start (mirror images through the existing mirrored-history theorem). -/
theorem sameOrbit_label (σ₀ : SymbolField) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (i : Nat)
    {e e' : LatticeHalfEdge} (h : SameOrbit (tiling (lapIter i σ₀)) e e') :
    historyParity σ₀ hb i e' = historyParity σ₀ hb i e := by
  rcases h with h | h
  · exact (historyParity_eq_of_connected σ₀ hb i h).symm
  · exact mirror_label_eq_entry σ₀ hb hρ i h

/-- **The compressed correctness predicate**: each coordinate is the actual crossing parity at its
representative's entry, at the fixed return. Stated in terms of actual history only. -/
def CompCorrect (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (sched : List ParityRequest)
    (w : Fin (cdim sched) → Parity) : Prop :=
  ∀ k : Fin (cdim sched), historyParity σ₀ hb i (sched[(repFin sched k).1]'(repFin sched k).2).entry = w k

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Every actual-history-correct D vector is constant on the classes.** -/
theorem classConstant_of_vecCorrect (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (vec : Fin (scheduleD R o ov items).length → Parity) (hvec : VecCorrect σ₀ hb i (scheduleD R o ov items) vec) :
    ClassConstant (scheduleD R o ov items) vec := by
  intro a
  rw [← hvec a, ← hvec (repPos (scheduleD R o ov items) a)]
  exact (sameOrbit_label σ₀ hb hρ i (scheduleD_rep_sameOrbit hR hb hρ o ho ov items a.1 a.2)).symm

/-- **Correctness at the representatives suffices for the expanded vector's `VecCorrect` premise.** -/
theorem vecCorrect_of_compCorrect (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w) :
    VecCorrect σ₀ hb i (scheduleD R o ov items) (expand (scheduleD R o ov items) w) := by
  intro a
  show historyParity σ₀ hb i ((scheduleD R o ov items)[a.1]'a.2).entry = w (coord (scheduleD R o ov items) a)
  rw [← hw (coord (scheduleD R o ov items) a)]
  exact ((sameOrbit_label σ₀ hb hρ i (scheduleD_rep_sameOrbit hR hb hρ o ho ov items a.1 a.2)).symm).trans
    (congrArg (fun f : Fin (scheduleD R o ov items).length =>
      historyParity σ₀ hb i ((scheduleD R o ov items)[f.1]'f.2).entry) (repFin_coord (scheduleD R o ov items) a)).symm

/-- Compression of a correct full vector is compressed-correct (no hypothesis beyond the vector's). -/
theorem compCorrect_of_vecCorrect (hb : BlockAligned σ₀) (sched : List ParityRequest)
    (vec : Fin sched.length → Parity) (hvec : VecCorrect σ₀ hb i sched vec) :
    CompCorrect σ₀ hb i sched (compress sched vec) :=
  fun k => hvec (repFin sched k)

/-- A correct full vector is the expansion of its (correct) compression. -/
theorem vecCorrect_expand_compress (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (vec : Fin (scheduleD R o ov items).length → Parity) (hvec : VecCorrect σ₀ hb i (scheduleD R o ov items) vec) :
    expand (scheduleD R o ov items) (compress (scheduleD R o ov items) vec) = vec :=
  expand_compress _ vec (classConstant_of_vecCorrect hR hb hρ o ho ov items vec hvec)

end Actual

/-! ## Integration with the unchanged D fold -/

/-- The compressed interface: the unchanged empty-cache D vector fold on the expanded vector. -/
noncomputable def compressedFold (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) : List ReceiptDX × CurveCache × List Event :=
  foldDXFromEmpty R o ov (decode (scheduleD R o ov items) (expand (scheduleD R o ov items) w)) items

section Operational
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))

/-- **A compatible full vector and its compression produce exactly the same completed execution.** -/
theorem compressedFold_eq_full (vec : Fin (scheduleD R o ov items).length → Parity)
    (h : ClassConstant (scheduleD R o ov items) vec) :
    compressedFold R o ov items (compress (scheduleD R o ov items) vec) =
      foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items := by
  unfold compressedFold
  rw [expand_compress _ vec h]

/-- The request events of the compressed interface are the schedule — one event per scheduled request,
whatever the number of coordinates. -/
theorem compressed_requests (w : Fin (cdim (scheduleD R o ov items)) → Parity) :
    ReceiptDX.requests (compressedFold R o ov items w).1 = scheduleD R o ov items :=
  foldDX_vector_requests R o ov items _

/-- The number of supplied coordinates is at most the number of request events. -/
theorem compressed_coordinates_le (w : Fin (cdim (scheduleD R o ov items)) → Parity) :
    cdim (scheduleD R o ov items) ≤ (ReceiptDX.requests (compressedFold R o ov items w).1).length := by
  rw [compressed_requests]
  exact cdim_le _

/-- **Exhaustion stays explicit** in the compressed interface. -/
theorem compressed_exhaustion_explicit (w : Fin (cdim (scheduleD R o ov items)) → Parity) :
    ∀ rc ∈ (compressedFold R o ov items w).1, ∀ (e : LatticeHalfEdge) (s : Nat),
      rc.result.raw.outcome = .exhausted e s →
      rc.result.input = none ∧ rc.result.value = none ∧ rc.result.cache = rc.cacheBefore :=
  vectorD_exhaustion_explicit R o ov items _

/-- D outcomes stay explicit, with their witnesses. -/
theorem compressed_axis_explicit (w : Fin (cdim (scheduleD R o ov items)) → Parity) :
    ∀ rc ∈ (compressedFold R o ov items w).1, ∀ (e' : LatticeHalfEdge) (wit : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' wit →
      rc.result.input = none ∧ rc.result.value = some 0 ∧
      rc.result.cache = rc.cacheBefore.insert rc.result.raw.path 0 ∧
      ∃ n, n ≤ rc.fuel ∧ (lookupTiling R o).curveGraph.power n (normalise R o rc.ctx.start) = e' ∧
        rc.cacheBefore.lookup e' = none ∧ AxisWitness R o e' wit :=
  vectorD_axis_explicit R o ov items _

/-- **Each external-input provenance root carries its compressed coordinate and representative**: the
recorded input of a receipt is a scheduled request at some position a, its supplied label is the coordinate
`w (coord a)`, and that coordinate's representative is `rep a`. -/
theorem compressed_input_root_coordinate (w : Fin (cdim (scheduleD R o ov items)) → Parity) (j : Nat)
    (rc : ReceiptDX) (hj : (compressedFold R o ov items w).1[j]? = some rc) (req : ParityRequest) (v : Parity)
    (hin : rc.result.input = some (req, v)) :
    ∃ a : Fin (scheduleD R o ov items).length, (scheduleD R o ov items)[a.1]'a.2 = req ∧
      v = w (coord (scheduleD R o ov items) a) ∧
      (reps (scheduleD R o ov items))[(coord (scheduleD R o ov items) a).1]'(coord (scheduleD R o ov items) a).2 =
        rep (scheduleD R o ov items) a.1 := by
  obtain ⟨a, ha, hv⟩ := vectorD_input_root_coordinate R o ov items _ j rc hj req v hin
  exact ⟨a, ha, hv, reps_coord _ a⟩

end Operational

/-! ## Actual-history soundness and conditional completeness, lifted -/

section Soundness
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Decision correctness of the compressed interface** under compressed correctness. -/
theorem compressed_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w) :
    ∀ rc ∈ (compressedFold R o ov items w).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v :=
  vectorD_decisions_correct hR hb hi hρ o ho ov hov items hvalid _ (vecCorrect_of_compCorrect hR hb hρ o ho ov items w hw)

/-- **Completion** under adequate supplied budgets. -/
theorem compressed_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (w : Fin (cdim (scheduleD R o ov items)) → Parity)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (compressedFold R o ov items w).1, ∃ v, rc.result.value = some v :=
  vectorD_complete hR hb o ho ov items _ hbudget

/-- Completion with correctness. -/
theorem compressed_complete_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (compressedFold R o ov items w).1, ∃ v, rc.result.value = some v ∧
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v :=
  vectorD_complete_correct hR hb hi hρ o ho ov hov items hvalid _ (vecCorrect_of_compCorrect hR hb hρ o ho ov items w hw) hbudget

/-- Every derived label of the compressed interface is the actual crossing parity of its key. -/
theorem compressed_prov_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w)
    {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvDX CurveCache.empty (compressedFold R o ov items w).1 b k v) : historyParity σ₀ hb i k = v :=
  vectorD_prov_history hR hb hi hρ o ho ov hov items hvalid _ (vecCorrect_of_compCorrect hR hb hρ o ho ov items w hw) h

/-- **D's zero label is independent of compressed-vector correctness.** -/
theorem compressed_axis_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) (w : Fin (cdim (scheduleD R o ov items)) → Parity) :
    ∀ rc ∈ (compressedFold R o ov items w).1, ∀ (e' : LatticeHalfEdge) (wit : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' wit →
      historyParity σ₀ hb i rc.ctx.start = 0 ∧ rc.result.value = some 0 :=
  vectorD_axis_history hR hb hρ o ho ov items hvalid _

theorem compressed_axis_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) (w : Fin (cdim (scheduleD R o ov items)) → Parity) :
    ∀ rc ∈ (compressedFold R o ov items w).1, ∀ (e' : LatticeHalfEdge) (wit : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' wit →
      rc.result.value = some 0 ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf 0 :=
  vectorD_axis_decision hR hb hi hρ o ho ov items hvalid _

/-- **Paired requests use one coordinate**: two recorded inputs whose requests lie at positions whose
components are equal or mirror images carry the same supplied label (positions are unique at an actual
return, so the recorded requests determine them). -/
theorem compressed_paired_inputs (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (rc rc' : ReceiptDX)
    (hrc : rc ∈ (compressedFold R o ov items w).1) (hrc' : rc' ∈ (compressedFold R o ov items w).1)
    (req req' : ParityRequest) (v v' : Parity) (hin : rc.result.input = some (req, v))
    (hin' : rc'.result.input = some (req', v')) (a a' : Fin (scheduleD R o ov items).length)
    (ha : (scheduleD R o ov items)[a.1]'a.2 = req) (ha' : (scheduleD R o ov items)[a'.1]'a'.2 = req')
    (hmirror : SameOrbit (tiling (lapIter i σ₀)) ((scheduleD R o ov items)[a.1]'a.2).entry
      ((scheduleD R o ov items)[a'.1]'a'.2).entry) : v = v' := by
  obtain ⟨b, hb₁, hv⟩ := foldDX_vector_inputs R o ov items _ rc hrc req v hin
  obtain ⟨b', hb₂, hv'⟩ := foldDX_vector_inputs R o ov items _ rc' hrc' req' v' hin'
  have hinj := scheduleD_posInjective hR hb o ho ov items
  have hab : a = b := Fin.ext (hinj a.1 b.1 a.2 b.2 (by rw [ha, hb₁]))
  have hab' : a' = b' := Fin.ext (hinj a'.1 b'.1 a'.2 b'.2 (by rw [ha', hb₂]))
  have hc : coord (scheduleD R o ov items) a = coord (scheduleD R o ov items) a' :=
    (scheduleD_coord_eq_iff hR hb hρ o ho ov items a a').mpr hmirror
  rw [hv, hv', ← hab, ← hab']
  show w (coord (scheduleD R o ov items) a) = w (coord (scheduleD R o ov items) a')
  rw [hc]

end Soundness

/-! ## Preparation and footprint determinism -/

section Footprint

/-- The parity inputs recorded by a D-aware fold carry the answer function's values. -/
theorem foldDX_input_value (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) :
    ∀ (items : List (DecisionContext × Nat)) (c : CurveCache) (req : ParityRequest) (v : Parity),
      Event.input req v ∈ (foldDX R o ov a items c).2.2 → v = a req := by
  intro items
  induction items with
  | nil => intro c req v h; cases h
  | cons x rest ih =>
    intro c req v h
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons] at h
    rcases List.mem_append.mp h with h | h
    · rw [CompletedD.mem_events_input] at h
      exact (traceDX_input_some R o ov a ctx c fuel req v h).2.2.2
    · exact ih _ req v h

/-- **The preparation footprint**: the events recorded while constructing the schedule (the empty-cache
dummy fold). Its parity inputs carry the constant dummy answer and no information. -/
noncomputable def prepFootprint (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) : List Event :=
  (foldDXFromEmpty R o ov dummyAnswer items).2.2

/-- **Schedule determinism from the preparation footprint**: a second oracle pair returning the recorded
answers on the query events of the schedule's construction constructs the same schedule. -/
theorem scheduleD_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (h : ∀ q, Event.query q ∈ prepFootprint R o ov items → q.AgreesWith R o' ov') :
    scheduleD R o' ov' items = scheduleD R o ov items := by
  have hag : ∀ ev ∈ prepFootprint R o ov items, ev.AgreesWith R o' ov' dummyAnswer := by
    intro ev hev
    cases ev with
    | query q => exact h q hev
    | input req v =>
      show dummyAnswer req = v
      exact (foldDX_input_value R o ov dummyAnswer items CurveCache.empty req v hev).symm
  unfold scheduleD foldDXFromEmpty
  rw [foldDX_det R o o' ov ov' dummyAnswer dummyAnswer items CurveCache.empty hag]

/-- The layout follows the schedule: equal schedules give equal dimensions, representatives lists and
representatives. -/
theorem layout_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (h : ∀ q, Event.query q ∈ prepFootprint R o ov items → q.AgreesWith R o' ov') :
    cdim (scheduleD R o' ov' items) = cdim (scheduleD R o ov items) ∧
    reps (scheduleD R o' ov' items) = reps (scheduleD R o ov items) ∧
    ∀ a, rep (scheduleD R o' ov' items) a = rep (scheduleD R o ov items) a :=
  partition_det (scheduleD_det R o o' ov ov' items h)

/-- **Explicit transport** of a compressed vector along an equality of schedules, through `Fin.cast`. -/
noncomputable def transportVec {S S' : List ParityRequest} (hS : S' = S) (w : Fin (cdim S) → Parity) :
    Fin (cdim S') → Parity :=
  fun k => w (Fin.cast (congrArg cdim hS) k)

theorem transport_expand_decode {S S' : List ParityRequest} (hS : S' = S) (w : Fin (cdim S) → Parity) :
    decode S' (expand S' (transportVec hS w)) = decode S (expand S w) := by
  subst hS
  rfl

/-- The interface for a SUPPLIED fixed layout: the unchanged fold on a fixed request list and vector. -/
noncomputable def fixedFold (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (S : List ParityRequest) (w : Fin (cdim S) → Parity)
    (items : List (DecisionContext × Nat)) : List ReceiptDX × CurveCache × List Event :=
  foldDXFromEmpty R o ov (decode S (expand S w)) items

/-- **Finite-footprint determinism for a supplied fixed layout**, from the unchanged D fold theorem. -/
theorem fixedFold_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (S : List ParityRequest) (w : Fin (cdim S) → Parity)
    (items : List (DecisionContext × Nat))
    (h : ∀ ev ∈ (fixedFold R o ov S w items).2.2, ev.AgreesWith R o' ov' (decode S (expand S w))) :
    fixedFold R o' ov' S w items = fixedFold R o ov S w items :=
  foldDX_det R o o' ov ov' _ _ items CurveCache.empty h

theorem compressedFold_eq_fixedFold (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) :
    compressedFold R o ov items w = fixedFold R o ov (scheduleD R o ov items) w items := rfl

/-- **The two footprints combined**: agreement on the preparation footprint's queries gives the same
schedule and layout; the vector is transported along that equality; agreement on the completed fold's
footprint then gives the same completed execution. -/
theorem compressedFold_footprint_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ prepFootprint R o ov items → q.AgreesWith R o' ov')
    (w : Fin (cdim (scheduleD R o ov items)) → Parity)
    (hfold : ∀ ev ∈ (compressedFold R o ov items w).2.2,
      ev.AgreesWith R o' ov' (decode (scheduleD R o ov items) (expand (scheduleD R o ov items) w))) :
    compressedFold R o' ov' items (transportVec (scheduleD_det R o o' ov ov' items hprep) w) =
      compressedFold R o ov items w := by
  unfold compressedFold
  rw [transport_expand_decode (scheduleD_det R o o' ov ov' items hprep) w]
  exact foldDX_det R o o' ov ov' _ _ items CurveCache.empty hfold

end Footprint

end TurmiteLean.Parity
