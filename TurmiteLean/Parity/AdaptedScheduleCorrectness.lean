import TurmiteLean.Parity.AdaptedSchedule

/-!
# Actual-history correctness and conditional completeness of the adapted schedule and its finite / compressed
vector interface, at the ORIGINAL start σ₀ and the ABSOLUTE return index i+2

Every statement instantiates a reviewed `RequestScheduleD` / `MirrorRecognition` / `MirrorPartition` /
`MirrorCompression` / `VectorInterfaceD` result at the new record R′ with the re-entry adapters, at the
ORIGINAL start σ₀ and the absolute index i+2 (`hR' : RealisesArcs R′ σ₀ (i + 2)`, the odd index i+2 from
`hi : i % 2 = 1`, the adapters' correctness at T_{i+2} from `rotorAdapter_correct` / `visAdapter_correct`);
no reviewed statement is changed. Three kinds of premise are kept apart:

* **Local geometry only** (realisation of the original record and correctness of the original rotor oracle at
  i, realisation of the new record at i+2): positional injectivity of the adapted schedule, DERIVED from the
  reviewed adapted request-distinctness theorem `adaptedFold_requests_distinct_entries`
  (`adaptedScheduleD_posInjective`) rather than assumed; hence every coordinate used and the receipt ↔ position
  ↔ coordinate correspondence at an actual return (`adaptedFold_vector_coordinate_actual`,
  `adaptedFold_vector_receipt_coordinate_actual`, `adaptedCompressed_input_root_actual`); the schedule-level
  facts, the saved-path recognition test through `reflectEntry` (the raw reflected half-edge never lies on a
  saved path), the coincidence with the semantic orbit relation and the classification of the compressed
  coordinates, all for THIS schedule at T_{i+2}; a class has at most two members — the only bound claimed.
  Reflection invariance enters where the reviewed results need it.
* **Semantic label premises at i+2**, scoped to the adapted schedule: `VecCorrect σ₀ hb (i + 2) …` for a full
  vector, `CompCorrect σ₀ hb (i + 2) …` for a compressed one. An actual-history-correct full vector is
  class-constant (`adaptedClassConstant_of_vecCorrect`), representative-label correctness suffices for the
  expanded vector (`adaptedVecCorrect_of_compCorrect`); with valid supplied contexts at i+2: cache soundness at
  i+2 for every receipt and the final cache, every returned label the actual crossing parity at i+2, every
  resolved decision `kind.bitOf` of it exactly once (`adaptedVector_sound`, `adaptedCompressed_sound`,
  `adaptedCompressed_decisions_correct`), every derived label correct (`adaptedCompressed_prov_history`), D's
  label without any vector premise (`adaptedCompressed_axis_history`), paired requests one coordinate
  (`adaptedCompressed_paired_inputs`). No premise concerns the dummy preparation's labels, and no earlier
  return's labels or vector is reused.
* **Completeness budgets**: the precise per-item period premise at T_{i+2} (`adaptedCompressed_complete`,
  `adaptedCompressed_complete_correct`); the completion check of returned-value availability is set under it
  (`adaptedCompressedComplete_of_budget`); without it, exhaustion stays explicit.

**Authentic hand-off corollaries** (`handoff_adaptedSchedule_actual`, `handoff_adaptedCompressed_sound`,
`handoff_adaptedCompressed_complete_correct`): R′'s realisation and the adapters' correctness are DERIVED
through `handoff_actual`, every upstream premise retained. The supplied contexts must be valid at i+2;
automatic next-stage context generation, a second full pipeline, iteration, joint cross-stage caches or
vectors, automatic budgets, extraction, residual elimination and Addendum 4 are outside this module.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Local geometry at T_{i+2}: injectivity, indexing, recognition, classification -/

section Geometry
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Positional injectivity of the adapted schedule at an actual return, DERIVED** from the reviewed adapted
request-distinctness theorem — local geometry only: no answer correctness, no visitedness correctness, no
oddness. -/
theorem adaptedScheduleD_posInjective (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) : PosInjective (adaptedScheduleD R o ov R' items) :=
  requestsD_posInjective (adaptedFoldDXFromEmpty R o ov R' dummyAnswer items).1
    (fun j j' rc rc' req req' v v' hjj hj hj' hin hin' heq =>
      adaptedFold_requests_distinct_entries hR hb o ho ov R' hR' dummyAnswer items CurveCache.empty j j' hjj rc rc'
        hj hj' req req' v v' hin hin' (congrArg ParityRequest.entry heq))

/-- On the derived injective schedule the reconstruction at the k-th request is the k-th coordinate. -/
theorem adaptedDecode_getElem_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (k : Fin (adaptedScheduleD R o ov R' items).length) :
    decode (adaptedScheduleD R o ov R' items) vec ((adaptedScheduleD R o ov R' items)[k.1]'k.2) = vec k :=
  decode_getElem _ (adaptedScheduleD_posInjective hR hb o ho ov R' hR' items) vec k.1 k.2

/-- **Every coordinate is used** at an actual return (injectivity derived, not assumed). -/
theorem adaptedFold_vector_coordinate_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (k : Fin (adaptedScheduleD R o ov R' items).length) :
    ∃ rc ∈ (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1,
      rc.result.input = some ((adaptedScheduleD R o ov R' items)[k.1]'k.2, vec k) :=
  adaptedFold_vector_coordinate R o ov R' items (adaptedScheduleD_posInjective hR hb o ho ov R' hR' items) vec k

/-- The k-th input event carries the k-th coordinate, at an actual return. -/
theorem adaptedFold_vector_input_getElem_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (k : Fin (adaptedScheduleD R o ov R' items).length) :
    (eventInputs (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).2.2)[k.1]? =
      some ((adaptedScheduleD R o ov R' items)[k.1]'k.2, vec k) :=
  adaptedFold_vector_input_getElem R o ov R' items (adaptedScheduleD_posInjective hR hb o ho ov R' hR' items) vec k

/-- **Receipts ↔ schedule positions ↔ coordinates at an actual return**: the receipt at position j with recorded
input (req, v) has its request at the schedule position p = `requestsBeforeD receipts j` (a valid Fin index), and
its supplied value is the p-th coordinate, which is also its returned value. -/
theorem adaptedFold_vector_receipt_coordinate_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) (j : Nat)
    (rc : ReceiptDX)
    (hj : (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1[j]? = some rc)
    (req : ParityRequest) (v : Parity) (hin : rc.result.input = some (req, v)) :
    ∃ hp : requestsBeforeD (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1 j <
        (adaptedScheduleD R o ov R' items).length,
      (adaptedScheduleD R o ov R' items)[requestsBeforeD
          (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1 j]'hp = req ∧
        v = vec ⟨requestsBeforeD (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1 j, hp⟩ ∧
        rc.result.value = some v := by
  obtain ⟨hp, hget⟩ := List.getElem?_eq_some_iff.mp (adaptedFold_vector_order R o ov R' items vec j rc hj req v hin)
  obtain ⟨hval, k, hk, hv⟩ :=
    adaptedFold_vector_receipt_value R o ov R' items vec rc (mem_of_getElemOpt _ _ _ hj) req v hin
  have hkp : k.1 = requestsBeforeD (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1 j :=
    adaptedScheduleD_posInjective hR hb o ho ov R' hR' items k.1 _ k.2 hp (hk.trans hget.symm)
  refine ⟨hp, hget, ?_, hval⟩
  rw [hv]
  exact congrArg vec (Fin.ext hkp)

/-- **Input roots at an actual return retain their scheduled position, compressed coordinate and
representative**: the receipt at position j with input (req, v) has its request at schedule position p, its value
is the compressed coordinate of p, and that coordinate's representative is `rep p`. -/
theorem adaptedCompressed_input_root_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) (j : Nat)
    (rc : ReceiptDX) (hj : (adaptedCompressedFold R o ov R' items w).1[j]? = some rc) (req : ParityRequest) (v : Parity)
    (hin : rc.result.input = some (req, v)) :
    ∃ hp : requestsBeforeD (adaptedCompressedFold R o ov R' items w).1 j < (adaptedScheduleD R o ov R' items).length,
      (adaptedScheduleD R o ov R' items)[requestsBeforeD (adaptedCompressedFold R o ov R' items w).1 j]'hp = req ∧
        v = w (coord (adaptedScheduleD R o ov R' items) ⟨requestsBeforeD (adaptedCompressedFold R o ov R' items w).1 j, hp⟩) ∧
        (reps (adaptedScheduleD R o ov R' items))[(coord (adaptedScheduleD R o ov R' items)
            ⟨requestsBeforeD (adaptedCompressedFold R o ov R' items w).1 j, hp⟩).1]'(coord (adaptedScheduleD R o ov R' items)
            ⟨requestsBeforeD (adaptedCompressedFold R o ov R' items w).1 j, hp⟩).2 =
          rep (adaptedScheduleD R o ov R' items) (requestsBeforeD (adaptedCompressedFold R o ov R' items w).1 j) := by
  obtain ⟨hp, hget, hv, _⟩ :=
    adaptedFold_vector_receipt_coordinate_actual hR hb o ho ov R' hR' items (expand (adaptedScheduleD R o ov R' items) w)
      j rc hj req v hin
  exact ⟨hp, hget, hv, reps_coord _ ⟨_, hp⟩⟩

/-- **The schedule-level facts at T_{i+2}**: each scheduled request's entry is an entry representative on its own
saved path, and the saved path is exactly the entry representatives of its component. -/
theorem adaptedScheduleD_request_facts (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (req : ParityRequest) (hreq : req ∈ adaptedScheduleD R o ov R' items) :
    TruchetOrientation.isEntry req.entry = true ∧ req.entry ∈ req.path ∧
      ∀ k, k ∈ req.path ↔
        (TruchetOrientation.isEntry k = true ∧ (tiling (lapIter (i + 2) σ₀)).CurveConnected req.entry k) :=
  scheduleD_request_facts hR' hb (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R') items req hreq

/-- Two scheduled requests on one T_{i+2} component are one request. -/
theorem adaptedScheduleD_connected_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (r r' : ParityRequest) (hr : r ∈ adaptedScheduleD R o ov R' items)
    (hr' : r' ∈ adaptedScheduleD R o ov R' items) (h : (tiling (lapIter (i + 2) σ₀)).CurveConnected r.entry r'.entry) :
    r = r' :=
  scheduleD_connected_eq hR' hb (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R') items r r' hr hr' h

/-- Distinct schedule positions lie on distinct T_{i+2} components. -/
theorem adaptedScheduleD_pos_distinct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (a b : Nat) (ha : a < (adaptedScheduleD R o ov R' items).length)
    (hbn : b < (adaptedScheduleD R o ov R' items).length) (hab : a ≠ b) :
    ¬ (tiling (lapIter (i + 2) σ₀)).CurveConnected ((adaptedScheduleD R o ov R' items)[a]).entry
      ((adaptedScheduleD R o ov R' items)[b]).entry := by
  intro h
  exact hab (adaptedScheduleD_posInjective hR hb o ho ov R' hR' items a b ha hbn
    (adaptedScheduleD_connected_eq hR hb o ho ov R' hR' items _ _ (List.getElem_mem ha) (List.getElem_mem hbn) h))

/-- Every scheduled request's entry lies on a T_{i+2} component that does not meet the mirror line. -/
theorem adaptedScheduleD_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) :
    ∀ req ∈ adaptedScheduleD R o ov R' items, ¬ MeetsLine (tiling (lapIter (i + 2) σ₀)) req.entry :=
  adaptedFold_scheduled_not_meetsLine hR hb o ho ov R' hR' dummyAnswer items CurveCache.empty

/-- **The saved-path recognition test at T_{i+2}**: `MirrorTest r r'` — the ENTRY-PRESERVING reflected
representative `reflectEntry r.entry` lies on r'’s saved path — holds exactly when that representative lies on r'’s
component. -/
theorem adaptedScheduleD_mirrorTest_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (r r' : ParityRequest) (hr : r ∈ adaptedScheduleD R o ov R' items)
    (hr' : r' ∈ adaptedScheduleD R o ov R' items) :
    MirrorTest r r' ↔ (tiling (lapIter (i + 2) σ₀)).CurveConnected (reflectEntry r.entry) r'.entry :=
  scheduleD_mirrorTest_iff hR' hb (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R') items
    r r' hr hr'

/-- **The raw reflected half-edge is never on a saved path**: the test uses `reflectEntry`, never the raw image. -/
theorem adaptedScheduleD_raw_image_not_mem (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (r r' : ParityRequest) (hr : r ∈ adaptedScheduleD R o ov R' items)
    (hr' : r' ∈ adaptedScheduleD R o ov R' items) : reflectHalfEdge r.entry ∉ r'.path :=
  scheduleD_raw_image_not_mem hR' hb (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R') items
    r r' hr hr'

/-- **The operational orbit relation is the semantic one at T_{i+2}** on this schedule. -/
theorem adaptedScheduleD_orbitRelated_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (r r' : ParityRequest) (hr : r ∈ adaptedScheduleD R o ov R' items)
    (hr' : r' ∈ adaptedScheduleD R o ov R' items) :
    OrbitRelated r r' ↔ SameOrbit (tiling (lapIter (i + 2) σ₀)) r.entry r'.entry :=
  scheduleD_orbitRelated_iff hR' hb hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R')
    items r r' hr hr'

/-- Relatedness of positions is the semantic orbit relation of their entries at T_{i+2}. -/
theorem adaptedScheduleD_relatedPos_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (a b : Nat) (ha : a < (adaptedScheduleD R o ov R' items).length)
    (hbn : b < (adaptedScheduleD R o ov R' items).length) :
    relatedPos (adaptedScheduleD R o ov R' items) a b ↔
      SameOrbit (tiling (lapIter (i + 2) σ₀)) ((adaptedScheduleD R o ov R' items)[a]).entry
        ((adaptedScheduleD R o ov R' items)[b]).entry :=
  scheduleD_relatedPos_iff hR' hb hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R')
    items a b ha hbn

/-- The representative of a position lies in its orbit at T_{i+2}. -/
theorem adaptedScheduleD_rep_sameOrbit (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (a : Nat) (ha : a < (adaptedScheduleD R o ov R' items).length) :
    SameOrbit (tiling (lapIter (i + 2) σ₀)) ((adaptedScheduleD R o ov R' items)[a]).entry
      ((adaptedScheduleD R o ov R' items)[rep (adaptedScheduleD R o ov R' items) a]'(Nat.lt_of_le_of_lt (rep_le _ a) ha)).entry :=
  scheduleD_rep_sameOrbit hR' hb hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R') items a ha

/-- **Classification at T_{i+2}**: two positions of this schedule share a compressed coordinate exactly when their
components are equal or mirror images. -/
theorem adaptedScheduleD_coord_eq_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (a b : Fin (adaptedScheduleD R o ov R' items).length) :
    coord (adaptedScheduleD R o ov R' items) a = coord (adaptedScheduleD R o ov R' items) b ↔
      SameOrbit (tiling (lapIter (i + 2) σ₀)) ((adaptedScheduleD R o ov R' items)[a.1]'a.2).entry
        ((adaptedScheduleD R o ov R' items)[b.1]'b.2).entry :=
  scheduleD_coord_eq_iff hR' hb hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R') items a b

/-- **A class of this schedule has at most two members** — the only bound claimed. -/
theorem adaptedScheduleD_class_le_two (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (a b b' : Fin (adaptedScheduleD R o ov R' items).length)
    (hab : coord (adaptedScheduleD R o ov R' items) a = coord (adaptedScheduleD R o ov R' items) b)
    (hab' : coord (adaptedScheduleD R o ov R' items) a = coord (adaptedScheduleD R o ov R' items) b')
    (hb₁ : b ≠ a) (hb₂ : b' ≠ a) : b = b' :=
  scheduleD_class_le_two hR' hb hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R') items
    a b b' hab hab' hb₁ hb₂

end Geometry

/-! ## Compatibility with actual history at i+2 -/

section Compatibility
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **An actual-history-correct full vector at i+2 is class-constant** on the adapted schedule. -/
theorem adaptedClassConstant_of_vecCorrect (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (hvec : VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) vec) :
    ClassConstant (adaptedScheduleD R o ov R' items) vec :=
  classConstant_of_vecCorrect hR' hb hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R')
    items vec hvec

/-- **Representative-label correctness at i+2 suffices for the expanded vector's `VecCorrect` at i+2.** -/
theorem adaptedVecCorrect_of_compCorrect (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hw : CompCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) w) :
    VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w) :=
  vecCorrect_of_compCorrect hR' hb hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R')
    items w hw

/-- Compression of a correct full vector is compressed-correct (no further hypothesis). -/
theorem adaptedCompCorrect_of_vecCorrect (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (hvec : VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) vec) :
    CompCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) (compress (adaptedScheduleD R o ov R' items) vec) :=
  compCorrect_of_vecCorrect hb _ vec hvec

/-- A correct full vector is the expansion of its compression. -/
theorem adaptedVecCorrect_expand_compress (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (hvec : VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) vec) :
    expand (adaptedScheduleD R o ov R' items) (compress (adaptedScheduleD R o ov R' items) vec) = vec :=
  vecCorrect_expand_compress hR' hb hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R')
    items vec hvec

/-- A correct full vector and its compression give exactly the same completed execution. -/
theorem adaptedCompressedFold_eq_full_of_vecCorrect (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (hvec : VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) vec) :
    adaptedCompressedFold R o ov R' items (compress (adaptedScheduleD R o ov R' items) vec) =
      adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items :=
  adaptedCompressedFold_eq_full R o ov R' items vec
    (adaptedClassConstant_of_vecCorrect hR hb hρ o ho ov R' hR' items vec hvec)

/-- **Paired requests use one coordinate**: two recorded inputs at positions whose T_{i+2} components are equal or
mirror images carry the same supplied label. -/
theorem adaptedCompressed_paired_inputs (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (rc rc' : ReceiptDX) (hrc : rc ∈ (adaptedCompressedFold R o ov R' items w).1)
    (hrc' : rc' ∈ (adaptedCompressedFold R o ov R' items w).1) (req req' : ParityRequest) (v v' : Parity)
    (hin : rc.result.input = some (req, v)) (hin' : rc'.result.input = some (req', v'))
    (a a' : Fin (adaptedScheduleD R o ov R' items).length) (ha : (adaptedScheduleD R o ov R' items)[a.1]'a.2 = req)
    (ha' : (adaptedScheduleD R o ov R' items)[a'.1]'a'.2 = req')
    (hmirror : SameOrbit (tiling (lapIter (i + 2) σ₀)) ((adaptedScheduleD R o ov R' items)[a.1]'a.2).entry
      ((adaptedScheduleD R o ov R' items)[a'.1]'a'.2).entry) : v = v' :=
  compressed_paired_inputs hR' hb hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R') items w
    rc rc' hrc hrc' req req' v v' hin hin' a a' ha ha' hmirror

end Compatibility

/-! ## Soundness at i+2 under the semantic label premises -/

section Soundness
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- Vector correctness at i+2 on the adapted schedule gives the answer-correctness premise at i+2 on the requests
the vector fold actually emits (through the first schedule position — no injectivity needed). -/
theorem adaptedAnswersCorrectOn_of_vec (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (hvec : VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) vec) :
    AnswersCorrectOn σ₀ hb (i + 2) (decode (adaptedScheduleD R o ov R' items) vec)
      (ReceiptDX.requests (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1) :=
  answersCorrectOn_foldD_of_vec σ₀ hb (i + 2) R' (rotorAdapter R o R') (visAdapter R ov R') items vec hvec

/-- **Soundness of the adapted vector interface at i+2**: every receipt's incoming and outgoing caches sound at i+2,
every returned label the actual crossing parity at i+2 and every resolved decision `kind.bitOf` of it exactly once,
the final cache sound with entry keys. -/
theorem adaptedVector_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (hvec : VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) vec) :
    (∀ rc ∈ (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1,
      CurveCache.Sound σ₀ hb (i + 2) rc.cacheBefore ∧ rc.cacheBefore.KeysEntry ∧ ValidContext σ₀ (i + 2) rc.ctx ∧
      CurveCache.Sound σ₀ hb (i + 2) rc.result.cache ∧
      ∀ v, rc.result.value = some v →
        historyParity σ₀ hb (i + 2) rc.ctx.start = v ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v) ∧
    CurveCache.Sound σ₀ hb (i + 2) (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).2.1 ∧
    (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).2.1.KeysEntry :=
  adaptedReceipts_sound hR hb hi hρ o ho ov hov R' hR' (decode (adaptedScheduleD R o ov R' items) vec) items CurveCache.empty
    hvalid (adaptedAnswersCorrectOn_of_vec hb o ov R' items vec hvec) (CurveCache.empty_sound σ₀ hb (i + 2))
    CurveCache.empty_keysEntry

/-- **Decision correctness of the adapted vector interface at i+2.** -/
theorem adaptedVector_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (hvec : VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) vec) :
    ∀ rc ∈ (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1, ∀ v,
      rc.result.value = some v → decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v :=
  vectorD_decisions_correct hR' hb (by omega) hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R')
    (visAdapter R ov R') (visAdapter_correct hR hb ov hov R') items hvalid vec hvec

/-- Every derived label of the adapted vector fold is the actual crossing parity of its key at i+2. -/
theorem adaptedVector_prov_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (hvec : VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) vec) {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvDX CurveCache.empty (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1 b k v) :
    historyParity σ₀ hb (i + 2) k = v :=
  adaptedProv_history hR hb hi hρ o ho ov hov R' hR' (decode (adaptedScheduleD R o ov R' items) vec) items CurveCache.empty
    hvalid (adaptedAnswersCorrectOn_of_vec hb o ov R' items vec hvec) (CurveCache.empty_sound σ₀ hb (i + 2))
    CurveCache.empty_keysEntry h

/-- **Completion with correctness of the adapted vector interface** under the precise per-item period premise at
T_{i+2}. -/
theorem adaptedVector_complete_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (hvec : VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) vec)
    (hbudget : ∀ x ∈ items,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise R' (rotorAdapter R o R') x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1,
      ∃ v, rc.result.value = some v ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v :=
  vectorD_complete_correct hR' hb (by omega) hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R')
    (visAdapter R ov R') (visAdapter_correct hR hb ov hov R') items hvalid vec hvec hbudget

/-- **Decision correctness of the adapted compressed interface at i+2** under compressed correctness at i+2. -/
theorem adaptedCompressed_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hw : CompCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) w) :
    ∀ rc ∈ (adaptedCompressedFold R o ov R' items w).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v :=
  compressed_decisions_correct hR' hb (by omega) hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R')
    (visAdapter R ov R') (visAdapter_correct hR hb ov hov R') items hvalid w hw

/-- **Soundness of the adapted compressed interface at i+2**: caches sound at i+2, values the actual crossing
parities at i+2, decisions `kind.bitOf` of them once, the final cache sound with entry keys. -/
theorem adaptedCompressed_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hw : CompCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) w) :
    (∀ rc ∈ (adaptedCompressedFold R o ov R' items w).1,
      CurveCache.Sound σ₀ hb (i + 2) rc.cacheBefore ∧ rc.cacheBefore.KeysEntry ∧ ValidContext σ₀ (i + 2) rc.ctx ∧
      CurveCache.Sound σ₀ hb (i + 2) rc.result.cache ∧
      ∀ v, rc.result.value = some v →
        historyParity σ₀ hb (i + 2) rc.ctx.start = v ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v) ∧
    CurveCache.Sound σ₀ hb (i + 2) (adaptedCompressedFold R o ov R' items w).2.1 ∧
    (adaptedCompressedFold R o ov R' items w).2.1.KeysEntry :=
  adaptedVector_sound hR hb hi hρ o ho ov hov R' hR' items hvalid (expand (adaptedScheduleD R o ov R' items) w)
    (adaptedVecCorrect_of_compCorrect hR hb hρ o ho ov R' hR' items w hw)

/-- Every derived label of the adapted compressed interface is the actual crossing parity of its key at i+2. -/
theorem adaptedCompressed_prov_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hw : CompCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) w) {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvDX CurveCache.empty (adaptedCompressedFold R o ov R' items w).1 b k v) : historyParity σ₀ hb (i + 2) k = v :=
  compressed_prov_history hR' hb (by omega) hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R')
    (visAdapter R ov R') (visAdapter_correct hR hb ov hov R') items hvalid w hw h

/-- **D's label needs no vector premise** at i+2: a D-resolved context's starting other arc has actual parity 0. -/
theorem adaptedCompressed_axis_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1)
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    ∀ rc ∈ (adaptedCompressedFold R o ov R' items w).1, ∀ (e' : LatticeHalfEdge) (wit : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' wit →
      historyParity σ₀ hb (i + 2) rc.ctx.start = 0 ∧ rc.result.value = some 0 :=
  compressed_axis_history hR' hb hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R')
    items hvalid w

theorem adaptedCompressed_axis_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1)
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    ∀ rc ∈ (adaptedCompressedFold R o ov R' items w).1, ∀ (e' : LatticeHalfEdge) (wit : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' wit →
      rc.result.value = some 0 ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf 0 :=
  compressed_axis_decision hR' hb (by omega) hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R')
    (visAdapter R ov R') items hvalid w

/-- The request population of the compressed interface lies off the mirror line at T_{i+2}. -/
theorem adaptedCompressed_requests_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    ∀ rc ∈ (adaptedCompressedFold R o ov R' items w).1, ∀ (req : ParityRequest) (v : Parity),
      rc.result.input = some (req, v) →
        ¬ MeetsLine (tiling (lapIter (i + 2) σ₀)) rc.ctx.start ∧ ¬ MeetsLine (tiling (lapIter (i + 2) σ₀)) req.entry :=
  vectorD_requests_not_meetsLine hR' hb (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R')
    items _

end Soundness

/-! ## Conditional completeness under the per-item period premise at T_{i+2} -/

section Completeness
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Completion** of the adapted compressed interface under the precise per-item period premise at T_{i+2}. -/
theorem adaptedCompressed_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hbudget : ∀ x ∈ items,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise R' (rotorAdapter R o R') x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (adaptedCompressedFold R o ov R' items w).1, ∃ v, rc.result.value = some v :=
  compressed_complete hR' hb (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R') items w hbudget

/-- **Completion with correctness** at i+2. -/
theorem adaptedCompressed_complete_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hw : CompCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov R' items) w)
    (hbudget : ∀ x ∈ items,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise R' (rotorAdapter R o R') x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (adaptedCompressedFold R o ov R' items w).1, ∃ v, rc.result.value = some v ∧
      decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v :=
  compressed_complete_correct hR' hb (by omega) hρ (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R')
    (visAdapter R ov R') (visAdapter_correct hR hb ov hov R') items hvalid w hw hbudget

/-- **The returned-value availability check is set** under the per-item period premise. -/
theorem adaptedCompressedComplete_of_budget (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hbudget : ∀ x ∈ items,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise R' (rotorAdapter R o R') x.1.start), L.length ≤ x.2) :
    adaptedCompressedComplete R o ov R' items w = true :=
  (adaptedCompressedComplete_iff R o ov R' items w).mpr (adaptedCompressed_complete hR hb o ho ov R' hR' items w hbudget)

/-- Under adequate budgets a context whose T_{i+2} component meets the mirror line resolves without a request. -/
theorem adaptedCompressed_meetsLine_no_request (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hbudget : ∀ x ∈ items,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise R' (rotorAdapter R o R') x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (adaptedCompressedFold R o ov R' items w).1,
      MeetsLine (tiling (lapIter (i + 2) σ₀)) rc.ctx.start → rc.result.input = none ∧ ∃ v, rc.result.value = some v :=
  vectorD_meetsLine_no_request hR' hb (rotorAdapter R o R') (rotorAdapter_correct hR hb o ho R') (visAdapter R ov R')
    items _ hbudget

end Completeness

/-! ## Authentic hand-off corollaries: realisation and adapter correctness derived, not assumed -/

section Handoff
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **The authentic hand-off: geometry, indexing and compatibility of the adapted schedule** — the handed state's
realisation and the adapters' correctness DERIVED through `handoff_actual`, the full upstream premises retained;
at the handed state every adapted schedule is positionally injective, its compressed coordinates classify the
T_{i+2} orbits of its requests, and every actual-history-correct vector at i+2 is class-constant. -/
theorem handoff_adaptedSchedule_actual {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
        RealisesArcs (handoff R D P hok o ov).state σ₀ (i + 2) ∧
        RotorOracleCorrect σ₀ hb (i + 2) (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor ∧
        VisOracleCorrect σ₀ hb (i + 2) (handoff R D P hok o ov).state.erase (handoff R D P hok o ov).vis ∧
        ∀ (items : List (DecisionContext × Nat)),
          PosInjective (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) ∧
          (∀ (a c : Fin (adaptedScheduleD R o ov (handoff R D P hok o ov).state items).length),
            coord (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) a =
                coord (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) c ↔
              SameOrbit (tiling (lapIter (i + 2) σ₀))
                ((adaptedScheduleD R o ov (handoff R D P hok o ov).state items)[a.1]'a.2).entry
                ((adaptedScheduleD R o ov (handoff R D P hok o ov).state items)[c.1]'c.2).entry) ∧
          ∀ (vec : Fin (adaptedScheduleD R o ov (handoff R D P hok o ov).state items).length → Parity),
            VecCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec →
              ClassConstant (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) vec := by
  obtain ⟨P, hok, hout, hreal, _, hrot, hvis, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  exact ⟨P, hok, hout, hreal, hrot, hvis, fun items =>
    ⟨adaptedScheduleD_posInjective hR hb o ho ov _ hreal items,
      fun a c => adaptedScheduleD_coord_eq_iff hR hb hρ o ho ov _ hreal items a c,
      fun vec hvec => adaptedClassConstant_of_vecCorrect hR hb hρ o ho ov _ hreal items vec hvec⟩⟩

/-- **The authentic hand-off: soundness of the adapted compressed interface at i+2**, with valid supplied contexts
at i+2 and representative-label correctness at i+2 on the adapted schedule. -/
theorem handoff_adaptedCompressed_sound {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
        ∀ (items : List (DecisionContext × Nat)), (∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) →
          ∀ (wA : Fin (cdim (adaptedScheduleD R o ov (handoff R D P hok o ov).state items)) → Parity),
            CompCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) wA →
              (∀ rc ∈ (adaptedCompressedFold R o ov (handoff R D P hok o ov).state items wA).1, ∀ v,
                rc.result.value = some v →
                  historyParity σ₀ hb (i + 2) rc.ctx.start = v ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v) ∧
              CurveCache.Sound σ₀ hb (i + 2) (adaptedCompressedFold R o ov (handoff R D P hok o ov).state items wA).2.1 ∧
              (adaptedCompressedFold R o ov (handoff R D P hok o ov).state items wA).2.1.KeysEntry := by
  obtain ⟨P, hok, hout, hreal, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  refine ⟨P, hok, hout, fun items hvalid wA hwA => ?_⟩
  obtain ⟨h1, h2, h3⟩ := adaptedCompressed_sound hR hb hi hρ o ho ov hov _ hreal items hvalid wA hwA
  exact ⟨fun rc hrc v hv => (h1 rc hrc).2.2.2.2 v hv, h2, h3⟩

/-- **The authentic hand-off: conditional completeness with correctness** under the precise per-item period premise
at T_{i+2} (stated with the handed rotor oracle); the returned-value availability check is set. -/
theorem handoff_adaptedCompressed_complete_correct {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (hi : i % 2 = 1) (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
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
        ∀ (items : List (DecisionContext × Nat)), (∀ x ∈ items, ValidContext σ₀ (i + 2) x.1) →
          ∀ (wA : Fin (cdim (adaptedScheduleD R o ov (handoff R D P hok o ov).state items)) → Parity),
            CompCorrect σ₀ hb (i + 2) (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) wA →
            (∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀))
              (normalise (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor x.1.start), L.length ≤ x.2) →
              (∀ rc ∈ (adaptedCompressedFold R o ov (handoff R D P hok o ov).state items wA).1, ∃ v,
                rc.result.value = some v ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v) ∧
              adaptedCompressedComplete R o ov (handoff R D P hok o ov).state items wA = true := by
  obtain ⟨P, hok, hout, hreal, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  exact ⟨P, hok, hout, fun items hvalid wA hwA hbud =>
    ⟨adaptedCompressed_complete_correct hR hb hi hρ o ho ov hov _ hreal items hvalid wA hwA hbud,
      adaptedCompressedComplete_of_budget hR hb o ho ov _ hreal items wA hbud⟩⟩

end Handoff

end TurmiteLean.Parity
