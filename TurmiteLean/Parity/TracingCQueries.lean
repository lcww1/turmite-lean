import TurmiteLean.Parity.TracingC
import TurmiteLean.Parity.TracingEQueries

/-!
# The query transcript of a cache-aware trace

`traceCQ` records the questions of `traceC`: possibly one rotor question for the normalisation (asked
BEFORE the first cache lookup, so it is asked even when the first state is an immediate hit), and at each
directed state a visitedness question for the probe (off dom(N)) and a rotor question for the step (off the
material). The cache lookup and the insertion ask nothing (`traceFromCQ_hit` records the empty transcript;
insertion appears only in the result's cache). Proved: the instrumented result is the uninstrumented one
(`traceCQ_fst`); every rotor question is outside the material and every visitedness question outside dom(N)
(`traceCQ_lawful`); finite-footprint determinism with the same initial cache and public inputs (`traceCQ_det`,
`traceC_det`); the event bound `transcriptC_length_le` (two events per directed state, the final probed
state and the closure step included, plus one for the normalisation — events, not distinct cells); the
visited-key bound `traceC_path_length` (one recorded key per directed state); and the empty-cache
correspondence with the cache-free transcript (`traceCQ_empty_snd`). No claim that an arc is traversed only
once across traces: an unresolved or exhausted prefix may be visited again, and the normalisation may
repeat a question.
-/

namespace TurmiteLean.Parity
open Classical

section Wrappers
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext)

/-- The instrumented cache-aware trace. -/
noncomputable def traceFromCQ (e₀ : LatticeHalfEdge) (c : CurveCache) :
    Nat → LatticeHalfEdge → Nat → List LatticeHalfEdge → TraceResult × List Query
  | 0, e, steps, path =>
    match c.lookup e with
    | some v => (⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩, [])
    | none =>
      if e.cell = ctx.cell ∧ e ≠ e₀ then
        (⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩, [])
      else
        match probeQ R ov e.cell e.side with
        | (some v, qs) => (⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩, qs)
        | (none, qs) => (⟨.exhausted e steps, e :: path, c⟩, qs)
  | fuel + 1, e, steps, path =>
    match c.lookup e with
    | some v => (⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩, [])
    | none =>
      if e.cell = ctx.cell ∧ e ≠ e₀ then
        (⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩, [])
      else
        match probeQ R ov e.cell e.side with
        | (some v, qs) => (⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩, qs)
        | (none, qs) =>
          if (traceStepQ R o e).1 = e₀ then (⟨.closedWithoutAnchor, e :: path, c⟩, qs ++ (traceStepQ R o e).2)
          else
            ((traceFromCQ e₀ c fuel (traceStepQ R o e).1 (steps + 1) (e :: path)).1,
              qs ++ (traceStepQ R o e).2 ++ (traceFromCQ e₀ c fuel (traceStepQ R o e).1 (steps + 1) (e :: path)).2)

/-- The public instrumented cache-aware tracer. -/
noncomputable def traceCQ (c : CurveCache) (fuel : Nat) : TraceResult × List Query :=
  ((traceFromCQ R o ov ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 []).1,
    (normaliseQ R o ctx.start).2 ++
      (traceFromCQ R o ov ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 []).2)

/-! ### Unfolding by cases -/

/-- A cache hit asks no question. -/
theorem traceFromCQ_hit (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (path : List LatticeHalfEdge) (v : Parity) (h : c.lookup e = some v) :
    traceFromCQ R o ov ctx e₀ c fuel e steps path = (⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩, []) := by
  cases fuel <;> simp only [traceFromCQ, h]

theorem traceFromCQ_E (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (path : List LatticeHalfEdge) (hm : c.lookup e = none) (hE : e.cell = ctx.cell ∧ e ≠ e₀) :
    traceFromCQ R o ov ctx e₀ c fuel e steps path =
      (⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩, []) := by
  have hc : (e.cell = ctx.cell ∧ e ≠ e₀) = True := eq_true hE
  cases fuel <;> simp only [traceFromCQ, hm, hc, ↓reduceIte]

theorem traceFromCQ_found (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge)
    (steps : Nat) (path : List LatticeHalfEdge) (v : Parity) (qs : List Query) (hm : c.lookup e = none)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (some v, qs)) :
    traceFromCQ R o ov ctx e₀ c fuel e steps path =
      (⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩, qs) := by
  cases fuel <;> simp only [traceFromCQ, hm, hE, ↓reduceIte, h]

theorem traceFromCQ_zero_none (e₀ : LatticeHalfEdge) (c : CurveCache) (e : LatticeHalfEdge) (steps : Nat)
    (path : List LatticeHalfEdge) (qs : List Query) (hm : c.lookup e = none)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (none, qs)) :
    traceFromCQ R o ov ctx e₀ c 0 e steps path = (⟨.exhausted e steps, e :: path, c⟩, qs) := by
  simp only [traceFromCQ, hm, hE, ↓reduceIte, h]

theorem traceFromCQ_succ_closed (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge)
    (steps : Nat) (path : List LatticeHalfEdge) (qs : List Query) (hm : c.lookup e = none)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (none, qs))
    (hc : (traceStepQ R o e).1 = e₀) :
    traceFromCQ R o ov ctx e₀ c (fuel + 1) e steps path =
      (⟨.closedWithoutAnchor, e :: path, c⟩, qs ++ (traceStepQ R o e).2) := by
  simp only [traceFromCQ, hm, hE, ↓reduceIte, h, hc]

theorem traceFromCQ_succ_cont (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge)
    (steps : Nat) (path : List LatticeHalfEdge) (qs : List Query) (hm : c.lookup e = none)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (none, qs))
    (hc : (traceStepQ R o e).1 ≠ e₀) :
    traceFromCQ R o ov ctx e₀ c (fuel + 1) e steps path =
      ((traceFromCQ R o ov ctx e₀ c fuel (traceStepQ R o e).1 (steps + 1) (e :: path)).1,
        qs ++ (traceStepQ R o e).2 ++
          (traceFromCQ R o ov ctx e₀ c fuel (traceStepQ R o e).1 (steps + 1) (e :: path)).2) := by
  simp only [traceFromCQ, hm, hE, ↓reduceIte, h, hc]

/-! ### The instrumented tracer computes the tracer -/

theorem traceFromCQ_fst (e₀ : LatticeHalfEdge) (c : CurveCache) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromCQ R o ov ctx e₀ c fuel e steps path).1 = traceFromC R o ov ctx e₀ c fuel e steps path := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromCQ_E R o ov ctx e₀ c 0 e steps path hl hE, traceFromC_E R o ov ctx e₀ c 0 e steps path hl hE]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hp' : probe R ov e.cell e.side = r := by rw [← probeQ_fst, hp]
        cases r with
        | none =>
          rw [traceFromCQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp,
            traceFromC_zero_none R o ov ctx e₀ c e steps path hl hE hp']
        | some v' =>
          rw [traceFromCQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp,
            traceFromC_found R o ov ctx e₀ c 0 e steps path v' hl hE hp']
    · rw [traceFromCQ_hit R o ov ctx e₀ c 0 e steps path v hl, traceFromC_hit R o ov ctx e₀ c 0 e steps path v hl]
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromCQ_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE,
          traceFromC_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hp' : probe R ov e.cell e.side = r := by rw [← probeQ_fst, hp]
        cases r with
        | none =>
          have hst := traceStepQ_fst R o e
          by_cases hc : (traceStepQ R o e).1 = e₀
          · rw [traceFromCQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hc,
              traceFromC_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp' (hst ▸ hc)]
          · rw [traceFromCQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hc,
              traceFromC_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp' (hst ▸ hc)]
            show (traceFromCQ R o ov ctx e₀ c fuel (traceStepQ R o e).1 (steps + 1) (e :: path)).1 = _
            rw [ih, hst]
        | some v' =>
          rw [traceFromCQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp,
            traceFromC_found R o ov ctx e₀ c (fuel + 1) e steps path v' hl hE hp']
    · rw [traceFromCQ_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl,
        traceFromC_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]

theorem traceCQ_fst (c : CurveCache) (fuel : Nat) : (traceCQ R o ov ctx c fuel).1 = traceC R o ov ctx c fuel := by
  show (traceFromCQ R o ov ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 []).1 = _
  rw [traceFromCQ_fst, normaliseQ_fst]
  rfl

/-! ### Every recorded question is lawful -/

theorem traceFromCQ_lawful (e₀ : LatticeHalfEdge) (c : CurveCache) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    ∀ q ∈ (traceFromCQ R o ov ctx e₀ c fuel e steps path).2, q.Lawful R := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromCQ_E R o ov ctx e₀ c 0 e steps path hl hE]
        intro q hq
        cases hq
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hqs : ∀ q ∈ qs, q.Lawful R := by
          have := probeQ_lawful R ov e.cell e.side
          rw [hp] at this
          exact this
        cases r with
        | none => rw [traceFromCQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp]; exact hqs
        | some v' => rw [traceFromCQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp]; exact hqs
    · rw [traceFromCQ_hit R o ov ctx e₀ c 0 e steps path v hl]
      intro q hq
      cases hq
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromCQ_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
        intro q hq
        cases hq
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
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
          · rw [traceFromCQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hc]
            intro q hq
            rcases List.mem_append.mp hq with h | h
            · exact hqs q h
            · exact hstq q h
          · rw [traceFromCQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hc]
            intro q hq
            rcases List.mem_append.mp hq with h | h
            · rcases List.mem_append.mp h with h' | h'
              · exact hqs q h'
              · exact hstq q h'
            · exact ih _ _ _ q h
        | some v' =>
          rw [traceFromCQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp]
          exact hqs
    · rw [traceFromCQ_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]
      intro q hq
      cases hq

/-- **Lawful access.** Every rotor question is outside the material and every visitedness question outside
dom(N); the cache lookup and insertion ask nothing. -/
theorem traceCQ_lawful (c : CurveCache) (fuel : Nat) : ∀ q ∈ (traceCQ R o ov ctx c fuel).2, q.Lawful R := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact normaliseQ_lawful R o ctx.start q h
  · exact traceFromCQ_lawful R o ov ctx _ c fuel _ 0 [] q h

/-! ### Event and key bounds -/

theorem traceFromCQ_length (e₀ : LatticeHalfEdge) (c : CurveCache) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromCQ R o ov ctx e₀ c fuel e steps path).2.length ≤ 2 * (fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromCQ_E R o ov ctx e₀ c 0 e steps path hl hE]
        simp
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hqs : qs.length ≤ 1 := by
          have := probeQ_length R ov e.cell e.side
          rw [hp] at this
          exact this
        cases r with
        | none =>
          rw [traceFromCQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp]
          show qs.length ≤ _
          omega
        | some v' =>
          rw [traceFromCQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp]
          show qs.length ≤ _
          omega
    · rw [traceFromCQ_hit R o ov ctx e₀ c 0 e steps path v hl]
      simp
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromCQ_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
        simp
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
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
          · rw [traceFromCQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hc]
            show (qs ++ (traceStepQ R o e).2).length ≤ _
            rw [List.length_append]
            omega
          · rw [traceFromCQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hc]
            show (qs ++ (traceStepQ R o e).2 ++ _).length ≤ _
            rw [List.length_append, List.length_append]
            have := ih (traceStepQ R o e).1 (steps + 1) (e :: path)
            omega
        | some v' =>
          rw [traceFromCQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp]
          show qs.length ≤ _
          omega
    · rw [traceFromCQ_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]
      simp

/-- At most two query events per directed state (the final probed state and the closure step included)
plus one for the normalisation — a bound on events, not on distinct cells. -/
theorem transcriptC_length_le (c : CurveCache) (fuel : Nat) :
    (traceCQ R o ov ctx c fuel).2.length ≤ 2 * (fuel + 1) + 1 := by
  show ((normaliseQ R o ctx.start).2 ++ _).length ≤ _
  rw [List.length_append]
  have h1 := normaliseQ_length R o ctx.start
  have h2 := traceFromCQ_length R o ov ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 []
  omega

/-- One recorded key per directed state: the observed path grows by at most `fuel + 1`. -/
theorem traceFromC_path_length (e₀ : LatticeHalfEdge) (c : CurveCache) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromC R o ov ctx e₀ c fuel e steps path).path.length ≤ path.length + fuel + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c 0 e steps path hl hE]
        show (e :: path).length ≤ _
        simp
      · rcases hp : probe R ov e.cell e.side with _ | v'
        · rw [traceFromC_zero_none R o ov ctx e₀ c e steps path hl hE hp]
          show (e :: path).length ≤ _
          simp
        · rw [traceFromC_found R o ov ctx e₀ c 0 e steps path v' hl hE hp]
          show (e :: path).length ≤ _
          simp
    · rw [traceFromC_hit R o ov ctx e₀ c 0 e steps path v hl]
      show (e :: path).length ≤ _
      simp
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
        show (e :: path).length ≤ _
        simp only [List.length_cons]
        omega
      · rcases hp : probe R ov e.cell e.side with _ | v'
        · by_cases hc : traceStep R o e = e₀
          · rw [traceFromC_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hc]
            show (e :: path).length ≤ _
            simp only [List.length_cons]
            omega
          · rw [traceFromC_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hc]
            have := ih (traceStep R o e) (steps + 1) (e :: path)
            simp only [List.length_cons] at this
            omega
        · rw [traceFromC_found R o ov ctx e₀ c (fuel + 1) e steps path v' hl hE hp]
          show (e :: path).length ≤ _
          simp only [List.length_cons]
          omega
    · rw [traceFromC_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]
      show (e :: path).length ≤ _
      simp only [List.length_cons]
      omega

theorem traceC_path_length (c : CurveCache) (fuel : Nat) : (traceC R o ov ctx c fuel).path.length ≤ fuel + 1 := by
  have := traceFromC_path_length R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 []
  simp only [List.length_nil] at this
  unfold traceC
  omega

/-! ### The empty-cache transcript is the cache-free transcript -/

theorem traceFromCQ_empty_snd (e₀ : LatticeHalfEdge) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromCQ R o ov ctx e₀ CurveCache.empty fuel e steps path).2 = (traceFromEQ R o ov ctx e₀ fuel e steps).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    have hl := CurveCache.lookup_empty e
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromCQ_E R o ov ctx e₀ CurveCache.empty 0 e steps path hl hE, traceFromEQ_E R o ov ctx e₀ 0 e steps hE]
    · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
      cases r with
      | none =>
        rw [traceFromCQ_zero_none R o ov ctx e₀ CurveCache.empty e steps path qs hl hE hp,
          traceFromEQ_zero_none R o ov ctx e₀ e steps qs hE hp]
      | some v' =>
        rw [traceFromCQ_found R o ov ctx e₀ CurveCache.empty 0 e steps path v' qs hl hE hp,
          traceFromEQ_found R o ov ctx e₀ 0 e steps v' qs hE hp]
  | succ fuel ih =>
    intro e steps path
    have hl := CurveCache.lookup_empty e
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromCQ_E R o ov ctx e₀ CurveCache.empty (fuel + 1) e steps path hl hE,
        traceFromEQ_E R o ov ctx e₀ (fuel + 1) e steps hE]
    · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
      cases r with
      | none =>
        by_cases hc : (traceStepQ R o e).1 = e₀
        · rw [traceFromCQ_succ_closed R o ov ctx e₀ CurveCache.empty fuel e steps path qs hl hE hp hc,
            traceFromEQ_succ_closed R o ov ctx e₀ fuel e steps qs hE hp hc]
        · rw [traceFromCQ_succ_cont R o ov ctx e₀ CurveCache.empty fuel e steps path qs hl hE hp hc,
            traceFromEQ_succ_cont R o ov ctx e₀ fuel e steps qs hE hp hc]
          show _ ++ _ ++ _ = _ ++ _ ++ _
          rw [ih]
      | some v' =>
        rw [traceFromCQ_found R o ov ctx e₀ CurveCache.empty (fuel + 1) e steps path v' qs hl hE hp,
          traceFromEQ_found R o ov ctx e₀ (fuel + 1) e steps v' qs hE hp]

theorem traceCQ_empty_snd (fuel : Nat) :
    (traceCQ R o ov ctx CurveCache.empty fuel).2 = (traceEQ R o ov ctx fuel).2 := by
  show (normaliseQ R o ctx.start).2 ++ _ = (normaliseQ R o ctx.start).2 ++ _
  rw [traceFromCQ_empty_snd]

end Wrappers

/-! ## Finite-footprint determinism -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext)

theorem traceFromCQ_det (e₀ : LatticeHalfEdge) (c : CurveCache) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (∀ q ∈ (traceFromCQ R o ov ctx e₀ c fuel e steps path).2, q.AgreesWith R o' ov') →
    traceFromCQ R o' ov' ctx e₀ c fuel e steps path = traceFromCQ R o ov ctx e₀ c fuel e steps path := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path h
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromCQ_E R o' ov' ctx e₀ c 0 e steps path hl hE, traceFromCQ_E R o ov ctx e₀ c 0 e steps path hl hE]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        cases r with
        | none =>
          rw [traceFromCQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp] at h
          have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
            rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
          rw [traceFromCQ_zero_none R o' ov' ctx e₀ c e steps path qs hl hE hpr,
            traceFromCQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp]
        | some v' =>
          rw [traceFromCQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp] at h
          have hpr : probeQ R ov' e.cell e.side = (some v', qs) := by
            rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
          rw [traceFromCQ_found R o' ov' ctx e₀ c 0 e steps path v' qs hl hE hpr,
            traceFromCQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp]
    · rw [traceFromCQ_hit R o' ov' ctx e₀ c 0 e steps path v hl, traceFromCQ_hit R o ov ctx e₀ c 0 e steps path v hl]
  | succ fuel ih =>
    intro e steps path h
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromCQ_E R o' ov' ctx e₀ c (fuel + 1) e steps path hl hE,
          traceFromCQ_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        cases r with
        | some v' =>
          rw [traceFromCQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp] at h
          have hpr : probeQ R ov' e.cell e.side = (some v', qs) := by
            rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
          rw [traceFromCQ_found R o' ov' ctx e₀ c (fuel + 1) e steps path v' qs hl hE hpr,
            traceFromCQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp]
        | none =>
          by_cases hc : (traceStepQ R o e).1 = e₀
          · rw [traceFromCQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hc] at h
            have hqs : ∀ q ∈ qs, q.AgreesWith R o' ov' :=
              fun q hq => h q (List.mem_append.mpr (Or.inl hq))
            have hstq : ∀ q ∈ (traceStepQ R o e).2, q.AgreesWith R o' ov' :=
              fun q hq => h q (List.mem_append.mpr (Or.inr hq))
            have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
              rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact hqs), hp]
            have hst := traceStepQ_det R o o' ov' e hstq
            have hc' : (traceStepQ R o' e).1 = e₀ := by rw [hst]; exact hc
            rw [traceFromCQ_succ_closed R o' ov' ctx e₀ c fuel e steps path qs hl hE hpr hc',
              traceFromCQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hc, hst]
          · rw [traceFromCQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hc] at h
            have hqs : ∀ q ∈ qs, q.AgreesWith R o' ov' :=
              fun q hq => h q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hq))))
            have hstq : ∀ q ∈ (traceStepQ R o e).2, q.AgreesWith R o' ov' :=
              fun q hq => h q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hq))))
            have hrest : ∀ q ∈ (traceFromCQ R o ov ctx e₀ c fuel (traceStepQ R o e).1 (steps + 1) (e :: path)).2,
                q.AgreesWith R o' ov' :=
              fun q hq => h q (List.mem_append.mpr (Or.inr hq))
            have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
              rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact hqs), hp]
            have hst := traceStepQ_det R o o' ov' e hstq
            have hc' : (traceStepQ R o' e).1 ≠ e₀ := by rw [hst]; exact hc
            rw [traceFromCQ_succ_cont R o' ov' ctx e₀ c fuel e steps path qs hl hE hpr hc',
              traceFromCQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hc, hst,
              ih (traceStepQ R o e).1 (steps + 1) (e :: path) hrest]
    · rw [traceFromCQ_hit R o' ov' ctx e₀ c (fuel + 1) e steps path v hl,
        traceFromCQ_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]

/-- **Finite-footprint determinism.** With the same initial cache, start and fuel, oracles returning the
recorded answers on the recorded questions of one execution give the same result and transcript. -/
theorem traceCQ_det (c : CurveCache) (fuel : Nat)
    (h : ∀ q ∈ (traceCQ R o ov ctx c fuel).2, q.AgreesWith R o' ov') :
    traceCQ R o' ov' ctx c fuel = traceCQ R o ov ctx c fuel := by
  have hn : ∀ q ∈ (normaliseQ R o ctx.start).2, q.AgreesWith R o' ov' :=
    fun q hq => h q (List.mem_append.mpr (Or.inl hq))
  have hrest : ∀ q ∈ (traceFromCQ R o ov ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 []).2,
      q.AgreesWith R o' ov' :=
    fun q hq => h q (List.mem_append.mpr (Or.inr hq))
  have hN := normaliseQ_det R o o' ov' ctx.start hn
  show (_, _) = (_, _)
  rw [hN, traceFromCQ_det R o o' ov ov' ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 [] hrest]

theorem traceC_det (c : CurveCache) (fuel : Nat)
    (h : ∀ q ∈ (traceCQ R o ov ctx c fuel).2, q.AgreesWith R o' ov') :
    traceC R o' ov' ctx c fuel = traceC R o ov ctx c fuel := by
  rw [← traceCQ_fst, ← traceCQ_fst, traceCQ_det R o o' ov ov' ctx c fuel h]

end Determinism

end TurmiteLean.Parity
