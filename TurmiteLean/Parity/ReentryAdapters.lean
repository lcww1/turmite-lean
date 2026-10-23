import TurmiteLean.Parity.Visited2Lookup
import TurmiteLean.Parity.ParityInput

/-!
# Re-entry adapters: correctly timed T_{i+2} oracles for a new record, from the original record and its
restricted T_i oracles

After the M6 target state S_{i+2} is assembled, the next stage of the pipeline expects, for its record R′, a
rotor oracle on the cells outside `R′.Material` and a visitedness oracle on the cells outside `R′.erase.NDom`,
both describing T_{i+2}. This module builds them from the ORIGINAL record `R` and its ORIGINAL restricted
T_i oracles `o` (rotor, outside `R.Material`) and `ov` (visitedness, outside `R.erase.NDom`), kept explicit as
adapter parameters:

* `rotorAdapter R o R′ c := R.rotorLookup2 o c.val` — the reviewed T_{i+2} rotor reconciliation: the stored
  rotor switched on F_i and F_{i+1} on the old material, the T_i answer elsewhere (untouched by the laps);
* `visAdapter R ov R′ u := visited2 R ov u.val` — the reviewed T_{i+2} visitedness lookup: forced on the
  record's Γ_i/Γ_{i+1} cells, the stored N inside the old dom(N), the T_i answer elsewhere.

No inclusion between the old and new domains is assumed: the adapters branch on the OLD domains of the
requested cell; the request's membership in the new domain is only its type. A request outside the new domain
may be answered by the old record with no external question (`rotorAdapter_old_material`,
`visAdapter_old_stored`, `visAdapter_forced`). The adapters are correct at T_{i+2} for ANY new record under the
LOCAL hypotheses — realisation of the original record, block alignment, correctness of the original oracles
(`rotorAdapter_correct`, `visAdapter_correct`) — which are separate from the hypotheses under which an
authentic assembly produces a particular R′ (`ReentryHandoff.lean`).

**Instrumentation.** `rotorAdapterQ` and `visAdapterQ` return the value with the ordered underlying T_i
questions (`Query`): none when the old record answers, exactly one external question otherwise. Proved:
exact projection (`rotorAdapterQ_fst`, `visAdapterQ_fst`), the branch laws, the explicit tile/rotor bridge
to the reviewed `lookupTile2Q` (`rotorAdapterQ_snd`, `lookupTile2Q_fst_eq_ofRotor`), lawful access in the
ORIGINAL domains (`rotorAdapterQ_lawful`, `visAdapterQ_lawful`: every rotor question outside `R.Material`,
every visitedness question outside `R.erase.NDom`), the local bound of at most one question per call
(`rotorAdapterQ_length`, `visAdapterQ_length`), finite-footprint determinism (`rotorAdapterQ_det`,
`visAdapterQ_det`), and the timestamp reconciliation of every emitted answer — a T_i answer is relabelled a
T_{i+2} answer only through the untouchedness identity (`rotorAdapterQ_answer_timestamps`, via
`rotor_offMaterial`) or the two-lap visitedness identity (`visAdapterQ_answer_timestamps`).

**Logical requests versus underlying queries.** `OracleRequest R′` is a logical request relative to the NEW
record (a cell outside `R′.Material` or outside `R′.erase.NDom`); a `Query` is a question actually sent to an
ORIGINAL oracle. `evalRequestQ` evaluates one request; `evalRequests` a finite request list, retaining the
requested values in order and the ordered underlying questions. Proved: projection (`evalRequests_fst`),
the ordered transcript (`evalRequests_snd`), lawful domains (`evalRequests_lawful`), the inherited event bound
(`evalRequests_length`: at most one question per request), the empty list (`evalRequests_nil`), appending
(`evalRequests_append`), repeated requests (`evalRequests_cons`, `evalRequests_repeat_external`: a repeated
external request is asked again — query events are not distinct cells; no memoisation, uniqueness or savings is
claimed), determinism from agreement on the first evaluation's footprint (`evalRequests_det`,
`evalRequests_det_events`), and correctness of every value at T_{i+2} (`evalRequests_correct`). A logical
request answered by the old record is not counted as an external question (`evalRequestQ_rotor_old`,
`evalRequestQ_vis_old`).
-/

namespace TurmiteLean.Parity
open Classical

section Adapters
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-! ## The adapters -/

/-- The T_{i+2} rotor adapter for the new record: the reviewed `rotorLookup2` of the original record. -/
noncomputable def rotorAdapter : {c : Cell // ¬ R'.Material c} → Rotor := fun c => R.rotorLookup2 o c.val

/-- The T_{i+2} visitedness adapter for the new record: the reviewed `visited2` lookup of the original record. -/
noncomputable def visAdapter : {u : Cell // ¬ R'.erase.NDom u} → Bool := fun u => visited2 R ov u.val

theorem rotorAdapter_apply (c : {c : Cell // ¬ R'.Material c}) : rotorAdapter R o R' c = R.rotorLookup2 o c.val := rfl
theorem visAdapter_apply (u : {u : Cell // ¬ R'.erase.NDom u}) : visAdapter R ov R' u = visited2 R ov u.val := rfl

/-- A request outside the NEW material at a cell of the OLD material is answered by the original record (the
F_i/F_{i+1}-reconciled stored rotor); no inclusion between the two materials is assumed. -/
theorem rotorAdapter_old_material (c : {c : Cell // ¬ R'.Material c}) (h : R.Material c.val) :
    rotorAdapter R o R' c = R.materialRotor2 c.val h :=
  R.rotorLookup2_material o c.val h

/-- Outside the old material the original T_i oracle answers. -/
theorem rotorAdapter_external (c : {c : Cell // ¬ R'.Material c}) (h : ¬ R.Material c.val) :
    rotorAdapter R o R' c = o ⟨c.val, h⟩ :=
  R.rotorLookup2_oracle o c.val h

theorem visAdapter_forced (u : {u : Cell // ¬ R'.erase.NDom u}) (h : ForcedVisited R u.val) :
    visAdapter R ov R' u = true :=
  visited2_forced R ov u.val h

/-- A request outside the NEW dom(N) at a cell of the OLD dom(N) is answered by the stored N. -/
theorem visAdapter_old_stored (u : {u : Cell // ¬ R'.erase.NDom u}) (hf : ¬ ForcedVisited R u.val)
    (hn : R.erase.NDom u.val) : visAdapter R ov R' u = R.erase.N ⟨u.val, hn⟩ := by
  rw [visAdapter_apply, visited2_not_forced R ov u.val hf, visitedLookup_stored R.erase ov u.val hn]

theorem visAdapter_external (u : {u : Cell // ¬ R'.erase.NDom u}) (hf : ¬ ForcedVisited R u.val)
    (hn : ¬ R.erase.NDom u.val) : visAdapter R ov R' u = ov ⟨u.val, hn⟩ := by
  rw [visAdapter_apply, visited2_not_forced R ov u.val hf, visitedLookup_oracle R.erase ov u.val hn]

/-! ## Instrumented adapters -/

/-- The instrumented rotor adapter: the T_{i+2} rotor with its underlying T_i questions — none on the old
material, one rotor question off it. -/
noncomputable def rotorAdapterQ (c : {c : Cell // ¬ R'.Material c}) : Rotor × List Query :=
  if h : R.Material c.val then (R.materialRotor2 c.val h, []) else (o ⟨c.val, h⟩, [.rotor c.val (o ⟨c.val, h⟩)])

/-- The instrumented visitedness adapter: the reviewed `visited2Q` at the requested cell. -/
noncomputable def visAdapterQ (u : {u : Cell // ¬ R'.erase.NDom u}) : Bool × List Query := visited2Q R ov u.val

theorem rotorAdapterQ_old_material (c : {c : Cell // ¬ R'.Material c}) (h : R.Material c.val) :
    rotorAdapterQ R o R' c = (R.materialRotor2 c.val h, []) := by
  simp only [rotorAdapterQ, h, ↓reduceDIte]

theorem rotorAdapterQ_external (c : {c : Cell // ¬ R'.Material c}) (h : ¬ R.Material c.val) :
    rotorAdapterQ R o R' c = (o ⟨c.val, h⟩, [.rotor c.val (o ⟨c.val, h⟩)]) := by
  simp only [rotorAdapterQ, h, ↓reduceDIte]

theorem rotorAdapterQ_snd_old (c : {c : Cell // ¬ R'.Material c}) (h : R.Material c.val) :
    (rotorAdapterQ R o R' c).2 = [] := by
  rw [rotorAdapterQ_old_material R o R' c h]

theorem rotorAdapterQ_snd_external (c : {c : Cell // ¬ R'.Material c}) (h : ¬ R.Material c.val) :
    (rotorAdapterQ R o R' c).2 = [.rotor c.val (o ⟨c.val, h⟩)] := by
  rw [rotorAdapterQ_external R o R' c h]

/-- **Exact projection**: the instrumented value is the adapter's value. -/
theorem rotorAdapterQ_fst (c : {c : Cell // ¬ R'.Material c}) : (rotorAdapterQ R o R' c).1 = rotorAdapter R o R' c := by
  by_cases h : R.Material c.val
  · rw [rotorAdapterQ_old_material R o R' c h, rotorAdapter_old_material R o R' c h]
  · rw [rotorAdapterQ_external R o R' c h, rotorAdapter_external R o R' c h]

/-- **The reviewed instrumentation, reused**: the adapter's questions are exactly those of the reviewed
instrumented T_{i+2} tile lookup at the requested cell. -/
theorem rotorAdapterQ_snd (c : {c : Cell // ¬ R'.Material c}) : (rotorAdapterQ R o R' c).2 = (lookupTile2Q R o c.val).2 := by
  by_cases h : R.Material c.val
  · rw [rotorAdapterQ_snd_old R o R' c h, lookupTile2Q_snd_material R o c.val h]
  · rw [rotorAdapterQ_snd_external R o R' c h, lookupTile2Q_snd_oracle R o c.val h]

/-- **Explicit tile/rotor conversion**: the reviewed looked-up tile is the tile of the adapter's rotor. -/
theorem lookupTile2Q_fst_eq_ofRotor (c : {c : Cell // ¬ R'.Material c}) :
    (lookupTile2Q R o c.val).1 = Tile.ofRotor (oddColour c.val) (rotorAdapterQ R o R' c).1 := by
  by_cases h : R.Material c.val
  · rw [rotorAdapterQ_old_material R o R' c h, lookupTile2Q_material R o c.val h]
  · rw [rotorAdapterQ_external R o R' c h, lookupTile2Q_oracle R o c.val h]

theorem rotorAdapterQ_rotorOnly (c : {c : Cell // ¬ R'.Material c}) :
    ∀ q ∈ (rotorAdapterQ R o R' c).2, ∃ r, q = .rotor c.val r ∧ ¬ R.Material c.val := by
  rw [rotorAdapterQ_snd]
  exact lookupTile2Q_rotorOnly R o c.val

theorem rotorAdapterQ_rotorOutside (c : {c : Cell // ¬ R'.Material c}) : ∀ q ∈ (rotorAdapterQ R o R' c).2, q.RotorOutside R := by
  rw [rotorAdapterQ_snd]
  exact lookupTile2Q_rotorOutside R o c.val

/-- **Lawful access in the ORIGINAL domain**: every emitted question is a rotor question outside `R.Material`. -/
theorem rotorAdapterQ_lawful (c : {c : Cell // ¬ R'.Material c}) : ∀ q ∈ (rotorAdapterQ R o R' c).2, q.Lawful R := by
  rw [rotorAdapterQ_snd]
  exact lookupTile2Q_lawful R o c.val

/-- **Local bound**: at most one underlying question per adapter call. -/
theorem rotorAdapterQ_length (c : {c : Cell // ¬ R'.Material c}) : (rotorAdapterQ R o R' c).2.length ≤ 1 := by
  rw [rotorAdapterQ_snd]
  exact lookupTile2Q_length R o c.val

/-- A cell of the old material is independent of the oracle. -/
theorem rotorAdapterQ_old_ext (o' : {c : Cell // ¬ R.Material c} → Rotor) (c : {c : Cell // ¬ R'.Material c})
    (h : R.Material c.val) : rotorAdapterQ R o R' c = rotorAdapterQ R o' R' c := by
  rw [rotorAdapterQ_old_material R o R' c h, rotorAdapterQ_old_material R o' R' c h]

/-- **Finite-footprint determinism**: an oracle returning the recorded answer on the recorded question gives
the same value and the same transcript. -/
theorem rotorAdapterQ_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (c : {c : Cell // ¬ R'.Material c})
    (h : ∀ q ∈ (rotorAdapterQ R o R' c).2, q.AgreesRotor R o') : rotorAdapterQ R o' R' c = rotorAdapterQ R o R' c := by
  by_cases hm : R.Material c.val
  · exact (rotorAdapterQ_old_ext R o R' o' c hm).symm
  · rw [rotorAdapterQ_snd_external R o R' c hm] at h
    have hq : (Query.rotor c.val (o ⟨c.val, hm⟩)).AgreesRotor R o' := h _ (List.mem_singleton.mpr rfl)
    have he : o' ⟨c.val, hm⟩ = o ⟨c.val, hm⟩ := hq hm
    rw [rotorAdapterQ_external R o R' c hm, rotorAdapterQ_external R o' R' c hm, he]

theorem visAdapterQ_apply (u : {u : Cell // ¬ R'.erase.NDom u}) : visAdapterQ R ov R' u = visited2Q R ov u.val := rfl

theorem visAdapterQ_fst (u : {u : Cell // ¬ R'.erase.NDom u}) : (visAdapterQ R ov R' u).1 = visAdapter R ov R' u :=
  visited2Q_fst R ov u.val

theorem visAdapterQ_forced (u : {u : Cell // ¬ R'.erase.NDom u}) (h : ForcedVisited R u.val) :
    visAdapterQ R ov R' u = (true, []) :=
  visited2Q_forced R ov u.val h

theorem visAdapterQ_old_stored (u : {u : Cell // ¬ R'.erase.NDom u}) (hf : ¬ ForcedVisited R u.val)
    (hn : R.erase.NDom u.val) : visAdapterQ R ov R' u = (R.erase.N ⟨u.val, hn⟩, []) :=
  visited2Q_stored R ov u.val hf hn

theorem visAdapterQ_external (u : {u : Cell // ¬ R'.erase.NDom u}) (hf : ¬ ForcedVisited R u.val)
    (hn : ¬ R.erase.NDom u.val) : visAdapterQ R ov R' u = (ov ⟨u.val, hn⟩, [.vis u.val (ov ⟨u.val, hn⟩)]) :=
  visited2Q_oracle R ov u.val hf hn

/-- **No question on a forced cell or a cell of the old dom(N)**, whatever the new domain says. -/
theorem visAdapterQ_noQuery (u : {u : Cell // ¬ R'.erase.NDom u}) (h : ForcedVisited R u.val ∨ R.erase.NDom u.val) :
    (visAdapterQ R ov R' u).2 = [] :=
  visited2Q_noQuery R ov u.val h

theorem visAdapterQ_snd_external (u : {u : Cell // ¬ R'.erase.NDom u}) (hf : ¬ ForcedVisited R u.val)
    (hn : ¬ R.erase.NDom u.val) : (visAdapterQ R ov R' u).2 = [.vis u.val (ov ⟨u.val, hn⟩)] :=
  visited2Q_snd_oracle R ov u.val hf hn

theorem visAdapterQ_visOutside (u : {u : Cell // ¬ R'.erase.NDom u}) : ∀ q ∈ (visAdapterQ R ov R' u).2, q.VisOutside R :=
  visited2Q_visOutside R ov u.val

/-- **Lawful access in the ORIGINAL domain**: every emitted question is a visitedness question outside
`R.erase.NDom`. -/
theorem visAdapterQ_lawful (u : {u : Cell // ¬ R'.erase.NDom u}) : ∀ q ∈ (visAdapterQ R ov R' u).2, q.Lawful R :=
  visited2Q_lawful R ov u.val

theorem visAdapterQ_length (u : {u : Cell // ¬ R'.erase.NDom u}) : (visAdapterQ R ov R' u).2.length ≤ 1 :=
  visited2Q_length R ov u.val

theorem visAdapterQ_det (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (u : {u : Cell // ¬ R'.erase.NDom u})
    (h : ∀ q ∈ (visAdapterQ R ov R' u).2, q.AgreesVis R ov') : visAdapterQ R ov' R' u = visAdapterQ R ov R' u :=
  visited2Q_det R ov ov' u.val h

/-! ## Logical requests, underlying queries, and the finite evaluator -/

/-- A logical oracle request relative to the NEW record: a rotor at a cell outside its material, or a
visitedness flag at a cell outside its dom(N). -/
inductive OracleRequest (R' : StoredArcState) where
  | rotor (c : {c : Cell // ¬ R'.Material c})
  | vis (u : {u : Cell // ¬ R'.erase.NDom u})

/-- The value of a logical request. -/
inductive OracleAnswer where
  | rotor (r : Rotor)
  | vis (b : Bool)

/-- The uninstrumented evaluation of one logical request. -/
noncomputable def evalRequest : OracleRequest R' → OracleAnswer
  | .rotor c => .rotor (rotorAdapter R o R' c)
  | .vis u => .vis (visAdapter R ov R' u)

/-- The instrumented evaluation of one logical request: its value and the ordered underlying T_i questions
(none when the original record answers, one otherwise). -/
noncomputable def evalRequestQ : OracleRequest R' → OracleAnswer × List Query
  | .rotor c => (.rotor (rotorAdapterQ R o R' c).1, (rotorAdapterQ R o R' c).2)
  | .vis u => (.vis (visAdapterQ R ov R' u).1, (visAdapterQ R ov R' u).2)

theorem evalRequestQ_rotor (c : {c : Cell // ¬ R'.Material c}) :
    evalRequestQ R o ov R' (.rotor c) = (.rotor (rotorAdapterQ R o R' c).1, (rotorAdapterQ R o R' c).2) := rfl

theorem evalRequestQ_vis (u : {u : Cell // ¬ R'.erase.NDom u}) :
    evalRequestQ R o ov R' (.vis u) = (.vis (visAdapterQ R ov R' u).1, (visAdapterQ R ov R' u).2) := rfl

/-- **Projection**: the instrumented value is the uninstrumented one. -/
theorem evalRequestQ_fst (r : OracleRequest R') : (evalRequestQ R o ov R' r).1 = evalRequest R o ov R' r := by
  cases r with
  | rotor c => exact congrArg OracleAnswer.rotor (rotorAdapterQ_fst R o R' c)
  | vis u => exact congrArg OracleAnswer.vis (visAdapterQ_fst R ov R' u)

/-- **A logical request is not an external question when the original record answers it**: a rotor request
at a cell of the old material asks nothing. -/
theorem evalRequestQ_rotor_old (c : {c : Cell // ¬ R'.Material c}) (h : R.Material c.val) :
    (evalRequestQ R o ov R' (.rotor c)).2 = [] :=
  rotorAdapterQ_snd_old R o R' c h

/-- Outside the old material a rotor request is exactly one external rotor question. -/
theorem evalRequestQ_rotor_external (c : {c : Cell // ¬ R'.Material c}) (h : ¬ R.Material c.val) :
    (evalRequestQ R o ov R' (.rotor c)).2 = [.rotor c.val (o ⟨c.val, h⟩)] :=
  rotorAdapterQ_snd_external R o R' c h

/-- A visitedness request at a forced cell or a cell of the old dom(N) asks nothing. -/
theorem evalRequestQ_vis_old (u : {u : Cell // ¬ R'.erase.NDom u}) (h : ForcedVisited R u.val ∨ R.erase.NDom u.val) :
    (evalRequestQ R o ov R' (.vis u)).2 = [] :=
  visAdapterQ_noQuery R ov R' u h

theorem evalRequestQ_vis_external (u : {u : Cell // ¬ R'.erase.NDom u}) (hf : ¬ ForcedVisited R u.val)
    (hn : ¬ R.erase.NDom u.val) : (evalRequestQ R o ov R' (.vis u)).2 = [.vis u.val (ov ⟨u.val, hn⟩)] :=
  visAdapterQ_snd_external R ov R' u hf hn

theorem evalRequestQ_lawful (r : OracleRequest R') : ∀ q ∈ (evalRequestQ R o ov R' r).2, q.Lawful R := by
  cases r with
  | rotor c => exact rotorAdapterQ_lawful R o R' c
  | vis u => exact visAdapterQ_lawful R ov R' u

theorem evalRequestQ_length (r : OracleRequest R') : (evalRequestQ R o ov R' r).2.length ≤ 1 := by
  cases r with
  | rotor c => exact rotorAdapterQ_length R o R' c
  | vis u => exact visAdapterQ_length R ov R' u

theorem evalRequestQ_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (r : OracleRequest R') (h : ∀ q ∈ (evalRequestQ R o ov R' r).2, q.AgreesWith R o' ov') :
    evalRequestQ R o' ov' R' r = evalRequestQ R o ov R' r := by
  cases r with
  | rotor c =>
    rw [evalRequestQ_rotor] at h
    have h' : ∀ q ∈ (rotorAdapterQ R o R' c).2, q.AgreesRotor R o' :=
      fun q hq => Query.agreesRotor_of_agreesWith R o' ov' q (h q hq)
    rw [evalRequestQ_rotor, evalRequestQ_rotor, rotorAdapterQ_det R o R' o' c h']
  | vis u =>
    rw [evalRequestQ_vis] at h
    have h' : ∀ q ∈ (visAdapterQ R ov R' u).2, q.AgreesVis R ov' :=
      fun q hq => Query.agreesVis_of_agreesWith R o' ov' q (h q hq)
    rw [evalRequestQ_vis, evalRequestQ_vis, visAdapterQ_det R ov R' ov' u h']

/-- **The finite request-list evaluator**: the requested values in order and the ordered underlying questions
(each request's questions, then the rest). -/
noncomputable def evalRequests : List (OracleRequest R') → List OracleAnswer × List Query
  | [] => ([], [])
  | r :: rs => ((evalRequestQ R o ov R' r).1 :: (evalRequests rs).1, (evalRequestQ R o ov R' r).2 ++ (evalRequests rs).2)

/-- The empty list asks nothing and returns nothing. -/
theorem evalRequests_nil : evalRequests R o ov R' [] = ([], []) := rfl

theorem evalRequests_cons (r : OracleRequest R') (rs : List (OracleRequest R')) :
    evalRequests R o ov R' (r :: rs) =
      ((evalRequestQ R o ov R' r).1 :: (evalRequests R o ov R' rs).1, (evalRequestQ R o ov R' r).2 ++ (evalRequests R o ov R' rs).2) := rfl

/-- **Projection**: the values are the uninstrumented evaluations, in order. -/
theorem evalRequests_fst (rs : List (OracleRequest R')) : (evalRequests R o ov R' rs).1 = rs.map (evalRequest R o ov R') := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [evalRequests_cons, List.map_cons, ← ih, evalRequestQ_fst]

/-- **The transcript**: the underlying questions of each request, in request order. -/
theorem evalRequests_snd (rs : List (OracleRequest R')) :
    (evalRequests R o ov R' rs).2 = rs.flatMap (fun r => (evalRequestQ R o ov R' r).2) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [evalRequests_cons, List.flatMap_cons, ← ih]

theorem evalRequests_append (l₁ l₂ : List (OracleRequest R')) :
    evalRequests R o ov R' (l₁ ++ l₂) =
      ((evalRequests R o ov R' l₁).1 ++ (evalRequests R o ov R' l₂).1, (evalRequests R o ov R' l₁).2 ++ (evalRequests R o ov R' l₂).2) := by
  induction l₁ with
  | nil => rfl
  | cons r rs ih =>
    rw [List.cons_append, evalRequests_cons, evalRequests_cons, ih]
    show (_ :: (_ ++ _), _ ++ (_ ++ _)) = (_ :: _ ++ _, _ ++ _ ++ _)
    rw [List.cons_append, List.append_assoc]

/-- **Lawful domains**: every underlying question is lawful for the ORIGINAL record. -/
theorem evalRequests_lawful (rs : List (OracleRequest R')) : ∀ q ∈ (evalRequests R o ov R' rs).2, q.Lawful R := by
  induction rs with
  | nil => intro q hq; cases hq
  | cons r rs ih =>
    intro q hq
    rw [evalRequests_cons] at hq
    rcases List.mem_append.mp hq with h | h
    · exact evalRequestQ_lawful R o ov R' r q h
    · exact ih q h

/-- **The inherited event bound**: at most one underlying question per request. -/
theorem evalRequests_length (rs : List (OracleRequest R')) : (evalRequests R o ov R' rs).2.length ≤ rs.length := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    rw [evalRequests_cons]
    show ((evalRequestQ R o ov R' r).2 ++ (evalRequests R o ov R' rs).2).length ≤ rs.length + 1
    rw [List.length_append]
    have := evalRequestQ_length R o ov R' r
    omega

/-- **Repeated requests are asked again**: a repeated external rotor request yields two identical query
events for one cell. No memoisation, uniqueness or savings is claimed; events are not distinct cells. -/
theorem evalRequests_repeat_external (c : {c : Cell // ¬ R'.Material c}) (h : ¬ R.Material c.val) :
    (evalRequests R o ov R' [.rotor c, .rotor c]).2 = [.rotor c.val (o ⟨c.val, h⟩), .rotor c.val (o ⟨c.val, h⟩)] := by
  rw [evalRequests_cons, evalRequests_cons, evalRequests_nil]
  show (evalRequestQ R o ov R' (.rotor c)).2 ++ ((evalRequestQ R o ov R' (.rotor c)).2 ++ []) = _
  rw [evalRequestQ_rotor_external R o ov R' c h]
  rfl

/-- **Finite-footprint determinism**: oracles agreeing with every underlying question of the first evaluation
give the same values and the same transcript. -/
theorem evalRequests_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (rs : List (OracleRequest R')) (h : ∀ q ∈ (evalRequests R o ov R' rs).2, q.AgreesWith R o' ov') :
    evalRequests R o' ov' R' rs = evalRequests R o ov R' rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [evalRequests_cons] at h
    have h1 : ∀ q ∈ (evalRequestQ R o ov R' r).2, q.AgreesWith R o' ov' :=
      fun q hq => h q (List.mem_append.mpr (Or.inl hq))
    have h2 : ∀ q ∈ (evalRequests R o ov R' rs).2, q.AgreesWith R o' ov' :=
      fun q hq => h q (List.mem_append.mpr (Or.inr hq))
    rw [evalRequests_cons, evalRequests_cons, evalRequestQ_det R o ov R' o' ov' r h1, ih h2]

/-- The underlying questions as events (the pipeline's event type), for the chronological accounting. -/
noncomputable def requestEvents (rs : List (OracleRequest R')) : List Event := (evalRequests R o ov R' rs).2.map Event.query

theorem requestEvents_lawful (rs : List (OracleRequest R')) : ∀ ev ∈ requestEvents R o ov R' rs, ev.Lawful R := by
  intro ev hev
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hev
  exact evalRequests_lawful R o ov R' rs q hq

theorem requestEvents_length (rs : List (OracleRequest R')) : (requestEvents R o ov R' rs).length ≤ rs.length := by
  unfold requestEvents
  rw [List.length_map]
  exact evalRequests_length R o ov R' rs

theorem requestEvents_nil : requestEvents R o ov R' [] = [] := rfl

/-- Determinism from agreement on the recorded EVENTS (any answer function: no parity input occurs). -/
theorem evalRequests_det_events (o' : {c : Cell // ¬ R.Material c} → Rotor) (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (a' : ParityRequest → Parity) (rs : List (OracleRequest R'))
    (h : ∀ ev ∈ requestEvents R o ov R' rs, ev.AgreesWith R o' ov' a') :
    evalRequests R o' ov' R' rs = evalRequests R o ov R' rs :=
  evalRequests_det R o ov R' o' ov' rs
    (fun q hq => h (Event.query q) (List.mem_map.mpr ⟨q, hq, rfl⟩))

end Adapters

/-! ## At an actual return: correctness at T_{i+2} and the timestamp reconciliation -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **The rotor adapter is correct at T_{i+2} for ANY new record**, under the LOCAL hypotheses: realisation of
the original record, block alignment and correctness of the original T_i rotor oracle. -/
theorem rotorAdapter_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (R' : StoredArcState) :
    RotorOracleCorrect σ₀ hb (i + 2) R' (rotorAdapter R o R') :=
  fun c => hR.rotorLookup2_correct hb o ho c.val

/-- **The visitedness adapter is correct at T_{i+2} for ANY new record**, under realisation of the original
record, block alignment and correctness of the original T_i visitedness oracle. -/
theorem visAdapter_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState) :
    VisOracleCorrect σ₀ hb (i + 2) R'.erase (visAdapter R ov R') :=
  fun u => visited2_correct hR hb ov hov u.val

theorem rotorAdapterQ_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (R' : StoredArcState)
    (c : {c : Cell // ¬ R'.Material c}) :
    (rotorAdapterQ R o R' c).1 = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols c.val) := by
  rw [rotorAdapterQ_fst]
  exact rotorAdapter_correct hR hb o ho R' c

theorem visAdapterQ_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (u : {u : Cell // ¬ R'.erase.NDom u}) :
    (visAdapterQ R ov R' u).1 = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u.val := by
  rw [visAdapterQ_fst]
  exact visAdapter_correct hR hb ov hov R' u

/-- **Timestamps of emitted rotor answers**: every underlying answer is the T_i rotor of its cell (the original
oracle's contract) AND the T_{i+2} rotor — the cell is outside the old material, hence untouched by laps i,
i+1 and i+2. A T_i answer is never relabelled without this identity. -/
theorem rotorAdapterQ_answer_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (R' : StoredArcState)
    (c : {c : Cell // ¬ R'.Material c}) :
    ∀ q ∈ (rotorAdapterQ R o R' c).2, ∃ r, q = .rotor c.val r ∧ ¬ R.Material c.val ∧
      r = rotorOf (lapIter i σ₀ c.val) ∧ r = rotorOf (lapIter (i + 2) σ₀ c.val) := by
  rw [rotorAdapterQ_snd]
  exact lookupTile2Q_answer_timestamps hR hb o ho c.val

/-- **Timestamps of emitted visitedness answers**: every underlying answer is the T_i flag of its cell AND the
T_{i+2} flag — the cell is off Γ_i and Γ_{i+1}, so the two-lap identity leaves its flag unchanged. -/
theorem visAdapterQ_answer_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (u : {u : Cell // ¬ R'.erase.NDom u}) :
    ∀ q ∈ (visAdapterQ R ov R' u).2, ∃ v, q = .vis u.val v ∧ ¬ R.erase.NDom u.val ∧ ¬ ForcedVisited R u.val ∧
      v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u.val ∧
      v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u.val :=
  visited2Q_answer_timestamps hR hb ov hov u.val

/-- The actual value of a logical request at the return of index `j`. -/
noncomputable def OracleRequest.actual (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) {R' : StoredArcState} :
    OracleRequest R' → OracleAnswer
  | .rotor c => .rotor (rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).symbols c.val))
  | .vis u => .vis ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).visited u.val)

/-- **Every requested value is the actual T_{i+2} value.** -/
theorem evalRequest_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (r : OracleRequest R') : evalRequest R o ov R' r = r.actual σ₀ hb (i + 2) := by
  cases r with
  | rotor c => exact congrArg OracleAnswer.rotor (rotorAdapter_correct hR hb o ho R' c)
  | vis u => exact congrArg OracleAnswer.vis (visAdapter_correct hR hb ov hov R' u)

theorem evalRequests_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (rs : List (OracleRequest R')) : (evalRequests R o ov R' rs).1 = rs.map (OracleRequest.actual σ₀ hb (i + 2)) := by
  rw [evalRequests_fst]
  exact List.map_congr_left (fun r _ => evalRequest_correct hR hb o ho ov hov R' r)

/-- **Timestamps of every emitted question of an evaluation**: a rotor answer outside the old material equal
to the T_i and the T_{i+2} rotor, or a visitedness answer outside the old dom(N) and off the forced cells equal
to the T_i and the T_{i+2} flag. -/
theorem evalRequests_answer_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (rs : List (OracleRequest R')) :
    ∀ q ∈ (evalRequests R o ov R' rs).2,
      (∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
      (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) := by
  induction rs with
  | nil => intro q hq; cases hq
  | cons r rs ih =>
    intro q hq
    rw [evalRequests_cons] at hq
    rcases List.mem_append.mp hq with h | h
    · cases r with
      | rotor c =>
        rw [evalRequestQ_rotor] at h
        obtain ⟨r, rfl, hm, h1, h2⟩ := rotorAdapterQ_answer_timestamps hR hb o ho R' c q h
        exact Or.inl ⟨c.val, r, rfl, hm, h1, h2⟩
      | vis u =>
        rw [evalRequestQ_vis] at h
        obtain ⟨v, rfl, hn, hf, h1, h2⟩ := visAdapterQ_answer_timestamps hR hb ov hov R' u q h
        exact Or.inr ⟨u.val, v, rfl, hn, hf, h1, h2⟩
    · exact ih q h

end Actual

end TurmiteLean.Parity
