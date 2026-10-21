import TurmiteLean.Parity.Tracing

/-!
# The query transcript of a trace

The oracle access of the tracer, made explicit. `Query` records one external question: a rotor question at a
cell with the answer, or a visitedness question at a cell with the answer. The instrumented wrappers return
the same values as the completed lookups together with the questions they asked (`lookupTileQ_fst`,
`probeQ_fst`, `traceStepQ_fst`, `normaliseQ_fst`, `traceQ_fst`): a cell of the material or of dom(N) is read
from the record and asks nothing (`lookupTileQ_material`, `probeQ_stored`); every recorded rotor question is
at a cell outside the material and every visitedness question at a cell outside dom(N) (`traceQ_lawful`).
There is no parity question: the only external answers are those two kinds, and every answer that affects
the traversal (the rotor at the current cell) or the anchor selection (the visitedness at the current cell
off dom(N)) is in the transcript. No per-cell parity oracle exists.

**Finite-footprint determinism** (`traceQ_det`): with the same refined record, start and fuel, a second pair
of oracles that returns the recorded answers on the recorded questions of one execution produces the same
outcome and the same transcript — agreement is required only at the queried cells, nothing is required at
unqueried ones. Caches are deferred, so the transcript counts query EVENTS: a cell may be asked more than
once; the only bound proved is on events, `transcript_length_le` (at most two per directed state plus one
for the normalisation), not on distinct cells.
-/

namespace TurmiteLean.Parity
open Classical

/-- One external question and its answer. -/
inductive Query where
  | rotor (x : Cell) (r : Rotor)
  | vis (u : Cell) (b : Bool)

/-- A question is lawful for the record when a rotor question is outside the material and a visitedness
question outside dom(N). -/
def Query.Lawful (R : StoredArcState) : Query → Prop
  | .rotor x _ => ¬ R.Material x
  | .vis u _ => ¬ R.erase.NDom u

/-- A second oracle pair agrees with a recorded question when it returns the recorded answer there. -/
def Query.AgreesWith (R : StoredArcState) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) : Query → Prop
  | .rotor x r => ∀ h : ¬ R.Material x, o' ⟨x, h⟩ = r
  | .vis u b => ∀ h : ¬ R.erase.NDom u, ov' ⟨u, h⟩ = b

section Wrappers
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- The looked-up tile with its questions: none on the material, one rotor question off it. -/
noncomputable def lookupTileQ (x : Cell) : Tile × List Query :=
  if h : R.Material x then (Tile.ofRotor (oddColour x) (R.materialRotor x h), [])
  else (Tile.ofRotor (oddColour x) (o ⟨x, h⟩), [.rotor x (o ⟨x, h⟩)])

theorem lookupTileQ_fst (x : Cell) : (lookupTileQ R o x).1 = lookupTiling R o x := by
  unfold lookupTileQ lookupTiling
  by_cases h : R.Material x
  · simp only [h, ↓reduceDIte]
    rw [R.rotorLookup_material o x h]
  · simp only [h, ↓reduceDIte]
    rw [R.rotorLookup_oracle o x h]

theorem lookupTileQ_material (x : Cell) (h : R.Material x) : (lookupTileQ R o x).2 = [] := by
  simp only [lookupTileQ, h, ↓reduceDIte]

theorem lookupTileQ_oracle (x : Cell) (h : ¬ R.Material x) :
    (lookupTileQ R o x).2 = [.rotor x (o ⟨x, h⟩)] := by
  simp only [lookupTileQ, h, ↓reduceDIte]

theorem lookupTileQ_lawful (x : Cell) : ∀ q ∈ (lookupTileQ R o x).2, q.Lawful R := by
  by_cases h : R.Material x
  · rw [lookupTileQ_material R o x h]
    intro q hq
    cases hq
  · rw [lookupTileQ_oracle R o x h]
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact h

theorem lookupTileQ_length (x : Cell) : (lookupTileQ R o x).2.length ≤ 1 := by
  by_cases h : R.Material x
  · rw [lookupTileQ_material R o x h]
    decide
  · rw [lookupTileQ_oracle R o x h]
    simp

/-- The probe with its questions: none on dom(N), one visitedness question off it. -/
noncomputable def probeQ (w : Cell) (k : Side) : Option Parity × List Query :=
  if h : R.erase.NDom w then (anchorValue R.erase w k none, [])
  else (anchorValue R.erase w k (some (ov ⟨w, h⟩)), [.vis w (ov ⟨w, h⟩)])

theorem probeQ_fst (w : Cell) (k : Side) : (probeQ R ov w k).1 = probe R ov w k := by
  unfold probeQ probe obsOf
  by_cases h : R.erase.NDom w
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]

theorem probeQ_stored (w : Cell) (k : Side) (h : R.erase.NDom w) : (probeQ R ov w k).2 = [] := by
  simp only [probeQ, h, ↓reduceDIte]

theorem probeQ_oracle (w : Cell) (k : Side) (h : ¬ R.erase.NDom w) :
    (probeQ R ov w k).2 = [.vis w (ov ⟨w, h⟩)] := by
  simp only [probeQ, h, ↓reduceDIte]

theorem probeQ_lawful (w : Cell) (k : Side) : ∀ q ∈ (probeQ R ov w k).2, q.Lawful R := by
  by_cases h : R.erase.NDom w
  · rw [probeQ_stored R ov w k h]
    intro q hq
    cases hq
  · rw [probeQ_oracle R ov w k h]
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact h

theorem probeQ_length (w : Cell) (k : Side) : (probeQ R ov w k).2.length ≤ 1 := by
  by_cases h : R.erase.NDom w
  · rw [probeQ_stored R ov w k h]
    decide
  · rw [probeQ_oracle R ov w k h]
    simp

/-- The step with its questions. -/
noncomputable def traceStepQ (e : LatticeHalfEdge) : LatticeHalfEdge × List Query :=
  (cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩, (lookupTileQ R o e.cell).2)

theorem traceStepQ_fst (e : LatticeHalfEdge) : (traceStepQ R o e).1 = traceStep R o e := by
  show cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ = _
  rw [lookupTileQ_fst]
  rfl

theorem traceStepQ_snd (e : LatticeHalfEdge) : (traceStepQ R o e).2 = (lookupTileQ R o e.cell).2 := rfl

/-- The normalisation with its questions. -/
noncomputable def normaliseQ (p : LatticeHalfEdge) : LatticeHalfEdge × List Query :=
  if TruchetOrientation.isEntry p = true then (p, [])
  else (⟨p.cell, (lookupTileQ R o p.cell).1.mate p.side⟩, (lookupTileQ R o p.cell).2)

theorem normaliseQ_fst (p : LatticeHalfEdge) : (normaliseQ R o p).1 = normalise R o p := by
  unfold normaliseQ normalise
  by_cases h : TruchetOrientation.isEntry p = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    show (⟨p.cell, (lookupTileQ R o p.cell).1.mate p.side⟩ : LatticeHalfEdge) = _
    rw [lookupTileQ_fst]
    rfl

theorem normaliseQ_lawful (p : LatticeHalfEdge) : ∀ q ∈ (normaliseQ R o p).2, q.Lawful R := by
  unfold normaliseQ
  by_cases h : TruchetOrientation.isEntry p = true
  · simp only [h, ↓reduceIte]
    intro q hq
    cases hq
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact lookupTileQ_lawful R o p.cell

theorem normaliseQ_length (p : LatticeHalfEdge) : (normaliseQ R o p).2.length ≤ 1 := by
  unfold normaliseQ
  by_cases h : TruchetOrientation.isEntry p = true
  · simp only [h, ↓reduceIte]
    decide
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact lookupTileQ_length R o p.cell

/-- The instrumented trace: the outcome and the transcript, in the order the questions were asked. -/
noncomputable def traceFromQ (e₀ : LatticeHalfEdge) : Nat → LatticeHalfEdge → Nat → TraceOutcome × List Query
  | 0, e, steps =>
    match probeQ R ov e.cell e.side with
    | (some v, qs) => (.foundCoreAnchor e.cell e.side v, qs)
    | (none, qs) => (.exhausted e steps, qs)
  | fuel + 1, e, steps =>
    match probeQ R ov e.cell e.side with
    | (some v, qs) => (.foundCoreAnchor e.cell e.side v, qs)
    | (none, qs) =>
      if (traceStepQ R o e).1 = e₀ then (.closedWithoutCoreAnchor, qs ++ (traceStepQ R o e).2)
      else
        ((traceFromQ e₀ fuel (traceStepQ R o e).1 (steps + 1)).1,
          qs ++ (traceStepQ R o e).2 ++ (traceFromQ e₀ fuel (traceStepQ R o e).1 (steps + 1)).2)

/-- The public instrumented tracer. -/
noncomputable def traceQ (p₀ : LatticeHalfEdge) (fuel : Nat) : TraceOutcome × List Query :=
  ((traceFromQ R o ov (normaliseQ R o p₀).1 fuel (normaliseQ R o p₀).1 0).1,
    (normaliseQ R o p₀).2 ++ (traceFromQ R o ov (normaliseQ R o p₀).1 fuel (normaliseQ R o p₀).1 0).2)

/-! ### Unfolding by cases on the probe -/

theorem traceFromQ_found (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (v : Parity)
    (qs : List Query) (h : probeQ R ov e.cell e.side = (some v, qs)) :
    traceFromQ R o ov e₀ fuel e steps = (.foundCoreAnchor e.cell e.side v, qs) := by
  cases fuel <;> simp only [traceFromQ, h]

theorem traceFromQ_zero_none (e₀ : LatticeHalfEdge) (e : LatticeHalfEdge) (steps : Nat) (qs : List Query)
    (h : probeQ R ov e.cell e.side = (none, qs)) :
    traceFromQ R o ov e₀ 0 e steps = (.exhausted e steps, qs) := by
  simp only [traceFromQ, h]

theorem traceFromQ_succ_closed (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (qs : List Query) (h : probeQ R ov e.cell e.side = (none, qs)) (hc : (traceStepQ R o e).1 = e₀) :
    traceFromQ R o ov e₀ (fuel + 1) e steps = (.closedWithoutCoreAnchor, qs ++ (traceStepQ R o e).2) := by
  simp only [traceFromQ, h, hc, ↓reduceIte]

theorem traceFromQ_succ_cont (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (qs : List Query) (h : probeQ R ov e.cell e.side = (none, qs)) (hc : (traceStepQ R o e).1 ≠ e₀) :
    traceFromQ R o ov e₀ (fuel + 1) e steps =
      ((traceFromQ R o ov e₀ fuel (traceStepQ R o e).1 (steps + 1)).1,
        qs ++ (traceStepQ R o e).2 ++ (traceFromQ R o ov e₀ fuel (traceStepQ R o e).1 (steps + 1)).2) := by
  simp only [traceFromQ, h, hc, ↓reduceIte]

/-! ### The instrumented tracer computes the tracer -/

theorem traceFromQ_fst (e₀ : LatticeHalfEdge) : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat),
    (traceFromQ R o ov e₀ fuel e steps).1 = traceFrom R o ov e₀ fuel e steps := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps
    rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
    have hp' : probe R ov e.cell e.side = r := by rw [← probeQ_fst, hp]
    cases r with
    | none => rw [traceFromQ_zero_none R o ov e₀ e steps qs hp, traceFrom_zero_none R o ov e₀ e steps hp']
    | some v => rw [traceFromQ_found R o ov e₀ 0 e steps v qs hp, traceFrom_found R o ov e₀ 0 e steps v hp']
  | succ fuel ih =>
    intro e steps
    rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
    have hp' : probe R ov e.cell e.side = r := by rw [← probeQ_fst, hp]
    cases r with
    | none =>
      have hst := traceStepQ_fst R o e
      by_cases hc : (traceStepQ R o e).1 = e₀
      · rw [traceFromQ_succ_closed R o ov e₀ fuel e steps qs hp hc,
          traceFrom_succ_closed R o ov e₀ fuel e steps hp' (hst ▸ hc)]
      · rw [traceFromQ_succ_cont R o ov e₀ fuel e steps qs hp hc,
          traceFrom_succ_cont R o ov e₀ fuel e steps hp' (hst ▸ hc)]
        show (traceFromQ R o ov e₀ fuel (traceStepQ R o e).1 (steps + 1)).1 = _
        rw [ih, hst]
    | some v =>
      rw [traceFromQ_found R o ov e₀ (fuel + 1) e steps v qs hp,
        traceFrom_found R o ov e₀ (fuel + 1) e steps v hp']

theorem traceQ_fst (p₀ : LatticeHalfEdge) (fuel : Nat) : (traceQ R o ov p₀ fuel).1 = trace R o ov p₀ fuel := by
  show (traceFromQ R o ov (normaliseQ R o p₀).1 fuel (normaliseQ R o p₀).1 0).1 = _
  rw [traceFromQ_fst, normaliseQ_fst]
  rfl

/-! ### Every recorded question is lawful -/

theorem traceFromQ_lawful (e₀ : LatticeHalfEdge) : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat),
    ∀ q ∈ (traceFromQ R o ov e₀ fuel e steps).2, q.Lawful R := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps
    rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
    have hqs : ∀ q ∈ qs, q.Lawful R := by
      have := probeQ_lawful R ov e.cell e.side
      rw [hp] at this
      exact this
    cases r with
    | none => rw [traceFromQ_zero_none R o ov e₀ e steps qs hp]; exact hqs
    | some v => rw [traceFromQ_found R o ov e₀ 0 e steps v qs hp]; exact hqs
  | succ fuel ih =>
    intro e steps
    rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
    have hqs : ∀ q ∈ qs, q.Lawful R := by
      have := probeQ_lawful R ov e.cell e.side
      rw [hp] at this
      exact this
    have hstq : ∀ q ∈ (traceStepQ R o e).2, q.Lawful R := by
      rw [traceStepQ_snd]
      exact lookupTileQ_lawful R o e.cell
    cases r with
    | none =>
      by_cases hc : (traceStepQ R o e).1 = e₀
      · rw [traceFromQ_succ_closed R o ov e₀ fuel e steps qs hp hc]
        intro q hq
        rcases List.mem_append.mp hq with h | h
        · exact hqs q h
        · exact hstq q h
      · rw [traceFromQ_succ_cont R o ov e₀ fuel e steps qs hp hc]
        intro q hq
        rcases List.mem_append.mp hq with h | h
        · rcases List.mem_append.mp h with h' | h'
          · exact hqs q h'
          · exact hstq q h'
        · exact ih _ _ q h
    | some v =>
      rw [traceFromQ_found R o ov e₀ (fuel + 1) e steps v qs hp]
      exact hqs

/-- **Lawful access.** Every rotor question of a trace is at a cell outside the material and every
visitedness question at a cell outside dom(N). -/
theorem traceQ_lawful (p₀ : LatticeHalfEdge) (fuel : Nat) : ∀ q ∈ (traceQ R o ov p₀ fuel).2, q.Lawful R := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact normaliseQ_lawful R o p₀ q h
  · exact traceFromQ_lawful R o ov _ fuel _ 0 q h

/-! ### The transcript length counts query events -/

theorem traceFromQ_length (e₀ : LatticeHalfEdge) : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat),
    (traceFromQ R o ov e₀ fuel e steps).2.length ≤ 2 * (fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps
    rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
    have hqs : qs.length ≤ 1 := by
      have := probeQ_length R ov e.cell e.side
      rw [hp] at this
      exact this
    cases r with
    | none =>
      rw [traceFromQ_zero_none R o ov e₀ e steps qs hp]
      show qs.length ≤ _
      omega
    | some v =>
      rw [traceFromQ_found R o ov e₀ 0 e steps v qs hp]
      show qs.length ≤ _
      omega
  | succ fuel ih =>
    intro e steps
    rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
    have hqs : qs.length ≤ 1 := by
      have := probeQ_length R ov e.cell e.side
      rw [hp] at this
      exact this
    have hst : (traceStepQ R o e).2.length ≤ 1 := by
      rw [traceStepQ_snd]
      exact lookupTileQ_length R o e.cell
    cases r with
    | none =>
      by_cases hc : (traceStepQ R o e).1 = e₀
      · rw [traceFromQ_succ_closed R o ov e₀ fuel e steps qs hp hc]
        show (qs ++ (traceStepQ R o e).2).length ≤ _
        rw [List.length_append]
        omega
      · rw [traceFromQ_succ_cont R o ov e₀ fuel e steps qs hp hc]
        show (qs ++ (traceStepQ R o e).2 ++ _).length ≤ _
        rw [List.length_append, List.length_append]
        have := ih (traceStepQ R o e).1 (steps + 1)
        omega
    | some v =>
      rw [traceFromQ_found R o ov e₀ (fuel + 1) e steps v qs hp]
      show qs.length ≤ _
      omega

/-- At most two query events per directed state (one visitedness, one rotor) plus one for the
normalisation: a bound on events, not on distinct cells (no cache is used). -/
theorem transcript_length_le (p₀ : LatticeHalfEdge) (fuel : Nat) :
    (traceQ R o ov p₀ fuel).2.length ≤ 2 * (fuel + 1) + 1 := by
  show ((normaliseQ R o p₀).2 ++ _).length ≤ _
  rw [List.length_append]
  have h1 := normaliseQ_length R o p₀
  have h2 := traceFromQ_length R o ov (normaliseQ R o p₀).1 fuel (normaliseQ R o p₀).1 0
  omega

end Wrappers

/-! ## Finite-footprint determinism -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)

theorem lookupTileQ_det (x : Cell) (h : ∀ q ∈ (lookupTileQ R o x).2, q.AgreesWith R o' ov') :
    lookupTileQ R o' x = lookupTileQ R o x := by
  by_cases hm : R.Material x
  · simp only [lookupTileQ, hm, ↓reduceDIte]
  · rw [lookupTileQ_oracle R o x hm] at h
    have hq : (Query.rotor x (o ⟨x, hm⟩)).AgreesWith R o' ov' := h _ (List.mem_singleton.mpr rfl)
    have he : o' ⟨x, hm⟩ = o ⟨x, hm⟩ := hq hm
    simp only [lookupTileQ, hm, ↓reduceDIte, he]

theorem probeQ_det (w : Cell) (k : Side) (h : ∀ q ∈ (probeQ R ov w k).2, q.AgreesWith R o' ov') :
    probeQ R ov' w k = probeQ R ov w k := by
  by_cases hn : R.erase.NDom w
  · simp only [probeQ, hn, ↓reduceDIte]
  · rw [probeQ_oracle R ov w k hn] at h
    have hq : (Query.vis w (ov ⟨w, hn⟩)).AgreesWith R o' ov' := h _ (List.mem_singleton.mpr rfl)
    have he : ov' ⟨w, hn⟩ = ov ⟨w, hn⟩ := hq hn
    simp only [probeQ, hn, ↓reduceDIte, he]

theorem traceStepQ_det (e : LatticeHalfEdge) (h : ∀ q ∈ (traceStepQ R o e).2, q.AgreesWith R o' ov') :
    traceStepQ R o' e = traceStepQ R o e := by
  unfold traceStepQ
  rw [lookupTileQ_det R o o' ov' e.cell h]

theorem normaliseQ_det (p : LatticeHalfEdge) (h : ∀ q ∈ (normaliseQ R o p).2, q.AgreesWith R o' ov') :
    normaliseQ R o' p = normaliseQ R o p := by
  unfold normaliseQ at h ⊢
  by_cases hp : TruchetOrientation.isEntry p = true
  · simp only [hp, ↓reduceIte]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [lookupTileQ_det R o o' ov' p.cell h]

theorem traceFromQ_det (e₀ : LatticeHalfEdge) : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat),
    (∀ q ∈ (traceFromQ R o ov e₀ fuel e steps).2, q.AgreesWith R o' ov') →
    traceFromQ R o' ov' e₀ fuel e steps = traceFromQ R o ov e₀ fuel e steps := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps h
    rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
    cases r with
    | none =>
      rw [traceFromQ_zero_none R o ov e₀ e steps qs hp] at h
      have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
        rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
      rw [traceFromQ_zero_none R o' ov' e₀ e steps qs hpr, traceFromQ_zero_none R o ov e₀ e steps qs hp]
    | some v =>
      rw [traceFromQ_found R o ov e₀ 0 e steps v qs hp] at h
      have hpr : probeQ R ov' e.cell e.side = (some v, qs) := by
        rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
      rw [traceFromQ_found R o' ov' e₀ 0 e steps v qs hpr, traceFromQ_found R o ov e₀ 0 e steps v qs hp]
  | succ fuel ih =>
    intro e steps h
    rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
    cases r with
    | some v =>
      rw [traceFromQ_found R o ov e₀ (fuel + 1) e steps v qs hp] at h
      have hpr : probeQ R ov' e.cell e.side = (some v, qs) := by
        rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
      rw [traceFromQ_found R o' ov' e₀ (fuel + 1) e steps v qs hpr,
        traceFromQ_found R o ov e₀ (fuel + 1) e steps v qs hp]
    | none =>
      by_cases hc : (traceStepQ R o e).1 = e₀
      · rw [traceFromQ_succ_closed R o ov e₀ fuel e steps qs hp hc] at h
        have hqs : ∀ q ∈ qs, q.AgreesWith R o' ov' :=
          fun q hq => h q (List.mem_append.mpr (Or.inl hq))
        have hstq : ∀ q ∈ (traceStepQ R o e).2, q.AgreesWith R o' ov' :=
          fun q hq => h q (List.mem_append.mpr (Or.inr hq))
        have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
          rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact hqs), hp]
        have hst := traceStepQ_det R o o' ov' e hstq
        have hc' : (traceStepQ R o' e).1 = e₀ := by rw [hst]; exact hc
        rw [traceFromQ_succ_closed R o' ov' e₀ fuel e steps qs hpr hc',
          traceFromQ_succ_closed R o ov e₀ fuel e steps qs hp hc, hst]
      · rw [traceFromQ_succ_cont R o ov e₀ fuel e steps qs hp hc] at h
        have hqs : ∀ q ∈ qs, q.AgreesWith R o' ov' :=
          fun q hq => h q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hq))))
        have hstq : ∀ q ∈ (traceStepQ R o e).2, q.AgreesWith R o' ov' :=
          fun q hq => h q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hq))))
        have hrest : ∀ q ∈ (traceFromQ R o ov e₀ fuel (traceStepQ R o e).1 (steps + 1)).2,
            q.AgreesWith R o' ov' :=
          fun q hq => h q (List.mem_append.mpr (Or.inr hq))
        have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
          rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact hqs), hp]
        have hst := traceStepQ_det R o o' ov' e hstq
        have hc' : (traceStepQ R o' e).1 ≠ e₀ := by rw [hst]; exact hc
        rw [traceFromQ_succ_cont R o' ov' e₀ fuel e steps qs hpr hc',
          traceFromQ_succ_cont R o ov e₀ fuel e steps qs hp hc, hst,
          ih (traceStepQ R o e).1 (steps + 1) hrest]

/-- **Finite-footprint determinism.** Oracles that return the recorded answers on the recorded questions of
one execution give the same outcome and the same transcript. -/
theorem traceQ_det (p₀ : LatticeHalfEdge) (fuel : Nat)
    (h : ∀ q ∈ (traceQ R o ov p₀ fuel).2, q.AgreesWith R o' ov') :
    traceQ R o' ov' p₀ fuel = traceQ R o ov p₀ fuel := by
  have hn : ∀ q ∈ (normaliseQ R o p₀).2, q.AgreesWith R o' ov' :=
    fun q hq => h q (List.mem_append.mpr (Or.inl hq))
  have hrest : ∀ q ∈ (traceFromQ R o ov (normaliseQ R o p₀).1 fuel (normaliseQ R o p₀).1 0).2,
      q.AgreesWith R o' ov' :=
    fun q hq => h q (List.mem_append.mpr (Or.inr hq))
  have hN := normaliseQ_det R o o' ov' p₀ hn
  show (_, _) = (_, _)
  rw [hN, traceFromQ_det R o o' ov ov' (normaliseQ R o p₀).1 fuel (normaliseQ R o p₀).1 0 hrest]

/-- The same, for the outcome of the public tracer. -/
theorem trace_det (p₀ : LatticeHalfEdge) (fuel : Nat)
    (h : ∀ q ∈ (traceQ R o ov p₀ fuel).2, q.AgreesWith R o' ov') :
    trace R o' ov' p₀ fuel = trace R o ov p₀ fuel := by
  rw [← traceQ_fst, ← traceQ_fst, traceQ_det R o o' ov ov' p₀ fuel h]

end Determinism

end TurmiteLean.Parity
