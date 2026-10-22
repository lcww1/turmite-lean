import TurmiteLean.Parity.TracingD
import TurmiteLean.Parity.TracingCQueries

/-!
# The query transcript of a D-aware trace

`traceDQ` records the questions of `traceD` in their actual order: possibly one rotor question for the
normalisation (asked BEFORE the first cache lookup, so even an immediate hit may carry it), and at each
recorded state a visitedness question for the core probe (off dom(N)) and — only if the probe is negative and
the state's own midpoint is not on the line — ONE rotor question for the tile at the current cell (off the
material), which is the geometry needed to inspect the other endpoint of the local arc; the SAME read then
supplies the advance when no D anchor is found (`traceFromDQ_succ_closed`, `traceFromDQ_succ_cont`: the
transcript carries the tile read once), and it is recorded at zero remaining fuel too
(`traceFromDQ_zero_none`). The cache lookup, the insertion, the coordinate tests and the return of D's
constant ask nothing (`traceFromDQ_hit`, `traceFromDQ_E`, `traceFromDQ_axisSelf` record no geometry).

Proved: the instrumented result is the uninstrumented one (`traceDQ_fst`); every rotor question is outside
the material and every visitedness question outside dom(N) (`traceDQ_lawful`); the event bound
`transcriptD_length_le` — at most two events per recorded state (the probe and the shared tile read) plus
one for the normalisation, events not distinct cells; and finite-footprint determinism (`traceDQ_det`,
`traceD_det`): oracles returning the recorded answers on the recorded questions of one execution give the
same outcome (D witness included), observed path, cache and transcript. Operational determinism is kept
separate from semantic oracle correctness.
-/

namespace TurmiteLean.Parity
open Classical

section Wrappers
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext)

/-- The instrumented D-aware trace: the tile read for the other endpoint is shared with the advance. -/
noncomputable def traceFromDQ (e₀ : LatticeHalfEdge) (c : CurveCache) :
    Nat → LatticeHalfEdge → Nat → List LatticeHalfEdge → TraceResultD × List Query
  | 0, e, steps, path =>
    match c.lookup e with
    | some v => (⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩, [])
    | none =>
      if e.cell = ctx.cell ∧ e ≠ e₀ then
        (⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩, [])
      else
        match probeQ R ov e.cell e.side with
        | (some v, qs) => (⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩, qs)
        | (none, qs) =>
          if OnMirrorLine e then (⟨.foundAxis e .self, e :: path, c.insert (e :: path) 0⟩, qs)
          else
            let tq := lookupTileQ R o e.cell
            if OnMirrorLine ⟨e.cell, tq.1.mate e.side⟩ then
              (⟨.foundAxis e .mate, e :: path, c.insert (e :: path) 0⟩, qs ++ tq.2)
            else (⟨.exhausted e steps, e :: path, c⟩, qs ++ tq.2)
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
          if OnMirrorLine e then (⟨.foundAxis e .self, e :: path, c.insert (e :: path) 0⟩, qs)
          else
            let tq := lookupTileQ R o e.cell
            if OnMirrorLine ⟨e.cell, tq.1.mate e.side⟩ then
              (⟨.foundAxis e .mate, e :: path, c.insert (e :: path) 0⟩, qs ++ tq.2)
            else if cross ⟨e.cell, tq.1.mate e.side⟩ = e₀ then
              (⟨.closedWithoutAnchor, e :: path, c⟩, qs ++ tq.2)
            else
              ((traceFromDQ e₀ c fuel (cross ⟨e.cell, tq.1.mate e.side⟩) (steps + 1) (e :: path)).1,
                qs ++ tq.2 ++ (traceFromDQ e₀ c fuel (cross ⟨e.cell, tq.1.mate e.side⟩) (steps + 1) (e :: path)).2)

/-- The public instrumented D-aware tracer. -/
noncomputable def traceDQ (c : CurveCache) (fuel : Nat) : TraceResultD × List Query :=
  ((traceFromDQ R o ov ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 []).1,
    (normaliseQ R o ctx.start).2 ++
      (traceFromDQ R o ov ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 []).2)

/-- The other endpoint of the local arc, as read by the instrumented lookup, is the restricted lookup's. -/
theorem tileQ_internal (e : LatticeHalfEdge) :
    (⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ : LatticeHalfEdge) = (lookupTiling R o).internal e := by
  rw [lookupTileQ_fst]
  rfl

theorem tileQ_step (e : LatticeHalfEdge) :
    cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ = traceStep R o e := by
  rw [tileQ_internal]
  rfl

/-! ### Unfolding by cases -/

theorem traceFromDQ_hit (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (path : List LatticeHalfEdge) (v : Parity) (h : c.lookup e = some v) :
    traceFromDQ R o ov ctx e₀ c fuel e steps path = (⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩, []) := by
  cases fuel <;> simp only [traceFromDQ, h]

theorem traceFromDQ_E (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (path : List LatticeHalfEdge) (hm : c.lookup e = none) (hE : e.cell = ctx.cell ∧ e ≠ e₀) :
    traceFromDQ R o ov ctx e₀ c fuel e steps path =
      (⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩, []) := by
  have hc : (e.cell = ctx.cell ∧ e ≠ e₀) = True := eq_true hE
  cases fuel <;> simp only [traceFromDQ, hm, hc, ↓reduceIte]

theorem traceFromDQ_found (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge)
    (steps : Nat) (path : List LatticeHalfEdge) (v : Parity) (qs : List Query) (hm : c.lookup e = none)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (some v, qs)) :
    traceFromDQ R o ov ctx e₀ c fuel e steps path =
      (⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩, qs) := by
  cases fuel <;> simp only [traceFromDQ, hm, hE, ↓reduceIte, h]

theorem traceFromDQ_axisSelf (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge)
    (steps : Nat) (path : List LatticeHalfEdge) (qs : List Query) (hm : c.lookup e = none)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (none, qs)) (hs : OnMirrorLine e) :
    traceFromDQ R o ov ctx e₀ c fuel e steps path = (⟨.foundAxis e .self, e :: path, c.insert (e :: path) 0⟩, qs) := by
  have hs' : OnMirrorLine e = True := eq_true hs
  cases fuel <;> simp only [traceFromDQ, hm, hE, ↓reduceIte, h, hs']

theorem traceFromDQ_axisMate (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge)
    (steps : Nat) (path : List LatticeHalfEdge) (qs : List Query) (hm : c.lookup e = none)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (none, qs)) (hs : ¬ OnMirrorLine e)
    (ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩) :
    traceFromDQ R o ov ctx e₀ c fuel e steps path =
      (⟨.foundAxis e .mate, e :: path, c.insert (e :: path) 0⟩, qs ++ (lookupTileQ R o e.cell).2) := by
  have hs' : OnMirrorLine e = False := eq_false hs
  have ht' : OnMirrorLine (⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ : LatticeHalfEdge) = True := eq_true ht
  cases fuel <;> simp only [traceFromDQ, hm, hE, ↓reduceIte, h, hs', ht']

theorem traceFromDQ_zero_none (e₀ : LatticeHalfEdge) (c : CurveCache) (e : LatticeHalfEdge) (steps : Nat)
    (path : List LatticeHalfEdge) (qs : List Query) (hm : c.lookup e = none)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (none, qs)) (hs : ¬ OnMirrorLine e)
    (ht : ¬ OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩) :
    traceFromDQ R o ov ctx e₀ c 0 e steps path = (⟨.exhausted e steps, e :: path, c⟩, qs ++ (lookupTileQ R o e.cell).2) := by
  have hs' : OnMirrorLine e = False := eq_false hs
  have ht' : OnMirrorLine (⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ : LatticeHalfEdge) = False := eq_false ht
  simp only [traceFromDQ, hm, hE, ↓reduceIte, h, hs', ht']

theorem traceFromDQ_succ_closed (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge)
    (steps : Nat) (path : List LatticeHalfEdge) (qs : List Query) (hm : c.lookup e = none)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (none, qs)) (hs : ¬ OnMirrorLine e)
    (ht : ¬ OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩)
    (hc : cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ = e₀) :
    traceFromDQ R o ov ctx e₀ c (fuel + 1) e steps path =
      (⟨.closedWithoutAnchor, e :: path, c⟩, qs ++ (lookupTileQ R o e.cell).2) := by
  have hs' : OnMirrorLine e = False := eq_false hs
  have ht' : OnMirrorLine (⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ : LatticeHalfEdge) = False := eq_false ht
  simp only [traceFromDQ, hm, hE, ↓reduceIte, h, hs', ht', hc]

theorem traceFromDQ_succ_cont (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge)
    (steps : Nat) (path : List LatticeHalfEdge) (qs : List Query) (hm : c.lookup e = none)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (none, qs)) (hs : ¬ OnMirrorLine e)
    (ht : ¬ OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩)
    (hc : cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ ≠ e₀) :
    traceFromDQ R o ov ctx e₀ c (fuel + 1) e steps path =
      ((traceFromDQ R o ov ctx e₀ c fuel (cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩) (steps + 1) (e :: path)).1,
        qs ++ (lookupTileQ R o e.cell).2 ++
          (traceFromDQ R o ov ctx e₀ c fuel (cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩) (steps + 1) (e :: path)).2) := by
  have hs' : OnMirrorLine e = False := eq_false hs
  have ht' : OnMirrorLine (⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ : LatticeHalfEdge) = False := eq_false ht
  simp only [traceFromDQ, hm, hE, ↓reduceIte, h, hs', ht', hc]

/-! ### The instrumented tracer computes the tracer -/

theorem traceFromDQ_fst (e₀ : LatticeHalfEdge) (c : CurveCache) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromDQ R o ov ctx e₀ c fuel e steps path).1 = traceFromD R o ov ctx e₀ c fuel e steps path := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o ov ctx e₀ c 0 e steps path hl hE, traceFromD_E R o ov ctx e₀ c 0 e steps path hl hE]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hp' : probe R ov e.cell e.side = r := by rw [← probeQ_fst, hp]
        cases r with
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c 0 e steps path qs hl hE hp hs,
              traceFromD_axisSelf R o ov ctx e₀ c 0 e steps path hl hE hp' hs]
          · have hti := tileQ_internal R o e
            by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · have ht' : OnMirrorLine ((lookupTiling R o).internal e) := by rw [← hti]; exact ht
              rw [traceFromDQ_axisMate R o ov ctx e₀ c 0 e steps path qs hl hE hp hs ht,
                traceFromD_axisMate R o ov ctx e₀ c 0 e steps path hl hE hp' hs ht']
            · have ht' : ¬ OnMirrorLine ((lookupTiling R o).internal e) := by rw [← hti]; exact ht
              rw [traceFromDQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp hs ht,
                traceFromD_zero_none R o ov ctx e₀ c e steps path hl hE hp' hs ht']
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp,
            traceFromD_found R o ov ctx e₀ c 0 e steps path v' hl hE hp']
    · rw [traceFromDQ_hit R o ov ctx e₀ c 0 e steps path v hl, traceFromD_hit R o ov ctx e₀ c 0 e steps path v hl]
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE,
          traceFromD_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hp' : probe R ov e.cell e.side = r := by rw [← probeQ_fst, hp]
        cases r with
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs,
              traceFromD_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp' hs]
          · have hti := tileQ_internal R o e
            have hst := tileQ_step R o e
            by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · have ht' : OnMirrorLine ((lookupTiling R o).internal e) := by rw [← hti]; exact ht
              rw [traceFromDQ_axisMate R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs ht,
                traceFromD_axisMate R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp' hs ht']
            · have ht' : ¬ OnMirrorLine ((lookupTiling R o).internal e) := by rw [← hti]; exact ht
              by_cases hc : cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ = e₀
              · rw [traceFromDQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc,
                  traceFromD_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp' hs ht' (hst ▸ hc)]
              · rw [traceFromDQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc,
                  traceFromD_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp' hs ht' (hst ▸ hc)]
                show (traceFromDQ R o ov ctx e₀ c fuel (cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩) (steps + 1) (e :: path)).1 = _
                rw [ih, hst]
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp,
            traceFromD_found R o ov ctx e₀ c (fuel + 1) e steps path v' hl hE hp']
    · rw [traceFromDQ_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl,
        traceFromD_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]

theorem traceDQ_fst (c : CurveCache) (fuel : Nat) : (traceDQ R o ov ctx c fuel).1 = traceD R o ov ctx c fuel := by
  show (traceFromDQ R o ov ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 []).1 = _
  rw [traceFromDQ_fst, normaliseQ_fst]
  rfl

/-! ### Every recorded question is lawful -/

theorem traceFromDQ_lawful (e₀ : LatticeHalfEdge) (c : CurveCache) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    ∀ q ∈ (traceFromDQ R o ov ctx e₀ c fuel e steps path).2, q.Lawful R := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o ov ctx e₀ c 0 e steps path hl hE]
        intro q hq
        cases hq
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hqs : ∀ q ∈ qs, q.Lawful R := by
          have := probeQ_lawful R ov e.cell e.side
          rw [hp] at this
          exact this
        have htq : ∀ q ∈ (lookupTileQ R o e.cell).2, q.Lawful R := lookupTileQ_lawful R o e.cell
        cases r with
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c 0 e steps path qs hl hE hp hs]
            exact hqs
          · by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · rw [traceFromDQ_axisMate R o ov ctx e₀ c 0 e steps path qs hl hE hp hs ht]
              intro q hq
              rcases List.mem_append.mp hq with h | h
              · exact hqs q h
              · exact htq q h
            · rw [traceFromDQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp hs ht]
              intro q hq
              rcases List.mem_append.mp hq with h | h
              · exact hqs q h
              · exact htq q h
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp]
          exact hqs
    · rw [traceFromDQ_hit R o ov ctx e₀ c 0 e steps path v hl]
      intro q hq
      cases hq
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
        intro q hq
        cases hq
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hqs : ∀ q ∈ qs, q.Lawful R := by
          have := probeQ_lawful R ov e.cell e.side
          rw [hp] at this
          exact this
        have htq : ∀ q ∈ (lookupTileQ R o e.cell).2, q.Lawful R := lookupTileQ_lawful R o e.cell
        cases r with
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs]
            exact hqs
          · by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · rw [traceFromDQ_axisMate R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs ht]
              intro q hq
              rcases List.mem_append.mp hq with h | h
              · exact hqs q h
              · exact htq q h
            · by_cases hc : cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ = e₀
              · rw [traceFromDQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc]
                intro q hq
                rcases List.mem_append.mp hq with h | h
                · exact hqs q h
                · exact htq q h
              · rw [traceFromDQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc]
                intro q hq
                rcases List.mem_append.mp hq with h | h
                · rcases List.mem_append.mp h with h' | h'
                  · exact hqs q h'
                  · exact htq q h'
                · exact ih _ _ _ q h
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp]
          exact hqs
    · rw [traceFromDQ_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]
      intro q hq
      cases hq

/-- **Lawful access.** Every rotor question is outside the material and every visitedness question outside
dom(N); the cache, the coordinate tests and D's constant ask nothing. -/
theorem traceDQ_lawful (c : CurveCache) (fuel : Nat) : ∀ q ∈ (traceDQ R o ov ctx c fuel).2, q.Lawful R := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact normaliseQ_lawful R o ctx.start q h
  · exact traceFromDQ_lawful R o ov ctx _ c fuel _ 0 [] q h

/-! ### The event bound -/

theorem traceFromDQ_length (e₀ : LatticeHalfEdge) (c : CurveCache) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromDQ R o ov ctx e₀ c fuel e steps path).2.length ≤ 2 * (fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o ov ctx e₀ c 0 e steps path hl hE]
        simp
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hqs : qs.length ≤ 1 := by
          have := probeQ_length R ov e.cell e.side
          rw [hp] at this
          exact this
        have htq : (lookupTileQ R o e.cell).2.length ≤ 1 := lookupTileQ_length R o e.cell
        cases r with
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c 0 e steps path qs hl hE hp hs]
            show qs.length ≤ _
            omega
          · by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · rw [traceFromDQ_axisMate R o ov ctx e₀ c 0 e steps path qs hl hE hp hs ht]
              show (qs ++ (lookupTileQ R o e.cell).2).length ≤ _
              rw [List.length_append]
              omega
            · rw [traceFromDQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp hs ht]
              show (qs ++ (lookupTileQ R o e.cell).2).length ≤ _
              rw [List.length_append]
              omega
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp]
          show qs.length ≤ _
          omega
    · rw [traceFromDQ_hit R o ov ctx e₀ c 0 e steps path v hl]
      simp
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
        simp
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hqs : qs.length ≤ 1 := by
          have := probeQ_length R ov e.cell e.side
          rw [hp] at this
          exact this
        have htq : (lookupTileQ R o e.cell).2.length ≤ 1 := lookupTileQ_length R o e.cell
        cases r with
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs]
            show qs.length ≤ _
            omega
          · by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · rw [traceFromDQ_axisMate R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs ht]
              show (qs ++ (lookupTileQ R o e.cell).2).length ≤ _
              rw [List.length_append]
              omega
            · by_cases hc : cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ = e₀
              · rw [traceFromDQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc]
                show (qs ++ (lookupTileQ R o e.cell).2).length ≤ _
                rw [List.length_append]
                omega
              · rw [traceFromDQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc]
                show (qs ++ (lookupTileQ R o e.cell).2 ++ _).length ≤ _
                rw [List.length_append, List.length_append]
                have := ih (cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩) (steps + 1) (e :: path)
                omega
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp]
          show qs.length ≤ _
          omega
    · rw [traceFromDQ_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]
      simp

/-- At most two query events per recorded state (the probe and the shared tile read, the latter also at zero
remaining fuel) plus one for the normalisation — events, not distinct cells. -/
theorem transcriptD_length_le (c : CurveCache) (fuel : Nat) :
    (traceDQ R o ov ctx c fuel).2.length ≤ 2 * (fuel + 1) + 1 := by
  show ((normaliseQ R o ctx.start).2 ++ _).length ≤ _
  rw [List.length_append]
  have h1 := normaliseQ_length R o ctx.start
  have h2 := traceFromDQ_length R o ov ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 []
  omega

end Wrappers

/-! ## Finite-footprint determinism -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext)

theorem traceFromDQ_det (e₀ : LatticeHalfEdge) (c : CurveCache) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (∀ q ∈ (traceFromDQ R o ov ctx e₀ c fuel e steps path).2, q.AgreesWith R o' ov') →
    traceFromDQ R o' ov' ctx e₀ c fuel e steps path = traceFromDQ R o ov ctx e₀ c fuel e steps path := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path h
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o' ov' ctx e₀ c 0 e steps path hl hE, traceFromDQ_E R o ov ctx e₀ c 0 e steps path hl hE]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        cases r with
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c 0 e steps path qs hl hE hp hs] at h
            have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
              rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
            rw [traceFromDQ_axisSelf R o' ov' ctx e₀ c 0 e steps path qs hl hE hpr hs,
              traceFromDQ_axisSelf R o ov ctx e₀ c 0 e steps path qs hl hE hp hs]
          · by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · rw [traceFromDQ_axisMate R o ov ctx e₀ c 0 e steps path qs hl hE hp hs ht] at h
              have hqs : ∀ q ∈ qs, q.AgreesWith R o' ov' := fun q hq => h q (List.mem_append.mpr (Or.inl hq))
              have htq : ∀ q ∈ (lookupTileQ R o e.cell).2, q.AgreesWith R o' ov' :=
                fun q hq => h q (List.mem_append.mpr (Or.inr hq))
              have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
                rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact hqs), hp]
              have htd := lookupTileQ_det R o o' ov' e.cell htq
              have ht' : OnMirrorLine ⟨e.cell, (lookupTileQ R o' e.cell).1.mate e.side⟩ := by rw [htd]; exact ht
              rw [traceFromDQ_axisMate R o' ov' ctx e₀ c 0 e steps path qs hl hE hpr hs ht',
                traceFromDQ_axisMate R o ov ctx e₀ c 0 e steps path qs hl hE hp hs ht, htd]
            · rw [traceFromDQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp hs ht] at h
              have hqs : ∀ q ∈ qs, q.AgreesWith R o' ov' := fun q hq => h q (List.mem_append.mpr (Or.inl hq))
              have htq : ∀ q ∈ (lookupTileQ R o e.cell).2, q.AgreesWith R o' ov' :=
                fun q hq => h q (List.mem_append.mpr (Or.inr hq))
              have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
                rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact hqs), hp]
              have htd := lookupTileQ_det R o o' ov' e.cell htq
              have ht' : ¬ OnMirrorLine ⟨e.cell, (lookupTileQ R o' e.cell).1.mate e.side⟩ := by rw [htd]; exact ht
              rw [traceFromDQ_zero_none R o' ov' ctx e₀ c e steps path qs hl hE hpr hs ht',
                traceFromDQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp hs ht, htd]
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp] at h
          have hpr : probeQ R ov' e.cell e.side = (some v', qs) := by
            rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
          rw [traceFromDQ_found R o' ov' ctx e₀ c 0 e steps path v' qs hl hE hpr,
            traceFromDQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp]
    · rw [traceFromDQ_hit R o' ov' ctx e₀ c 0 e steps path v hl, traceFromDQ_hit R o ov ctx e₀ c 0 e steps path v hl]
  | succ fuel ih =>
    intro e steps path h
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o' ov' ctx e₀ c (fuel + 1) e steps path hl hE,
          traceFromDQ_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        cases r with
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp] at h
          have hpr : probeQ R ov' e.cell e.side = (some v', qs) := by
            rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
          rw [traceFromDQ_found R o' ov' ctx e₀ c (fuel + 1) e steps path v' qs hl hE hpr,
            traceFromDQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp]
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs] at h
            have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
              rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
            rw [traceFromDQ_axisSelf R o' ov' ctx e₀ c (fuel + 1) e steps path qs hl hE hpr hs,
              traceFromDQ_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs]
          · by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · rw [traceFromDQ_axisMate R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs ht] at h
              have hqs : ∀ q ∈ qs, q.AgreesWith R o' ov' := fun q hq => h q (List.mem_append.mpr (Or.inl hq))
              have htq : ∀ q ∈ (lookupTileQ R o e.cell).2, q.AgreesWith R o' ov' :=
                fun q hq => h q (List.mem_append.mpr (Or.inr hq))
              have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
                rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact hqs), hp]
              have htd := lookupTileQ_det R o o' ov' e.cell htq
              have ht' : OnMirrorLine ⟨e.cell, (lookupTileQ R o' e.cell).1.mate e.side⟩ := by rw [htd]; exact ht
              rw [traceFromDQ_axisMate R o' ov' ctx e₀ c (fuel + 1) e steps path qs hl hE hpr hs ht',
                traceFromDQ_axisMate R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs ht, htd]
            · by_cases hc : cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ = e₀
              · rw [traceFromDQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc] at h
                have hqs : ∀ q ∈ qs, q.AgreesWith R o' ov' := fun q hq => h q (List.mem_append.mpr (Or.inl hq))
                have htq : ∀ q ∈ (lookupTileQ R o e.cell).2, q.AgreesWith R o' ov' :=
                  fun q hq => h q (List.mem_append.mpr (Or.inr hq))
                have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
                  rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact hqs), hp]
                have htd := lookupTileQ_det R o o' ov' e.cell htq
                have ht' : ¬ OnMirrorLine ⟨e.cell, (lookupTileQ R o' e.cell).1.mate e.side⟩ := by rw [htd]; exact ht
                have hc' : cross ⟨e.cell, (lookupTileQ R o' e.cell).1.mate e.side⟩ = e₀ := by rw [htd]; exact hc
                rw [traceFromDQ_succ_closed R o' ov' ctx e₀ c fuel e steps path qs hl hE hpr hs ht' hc',
                  traceFromDQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc, htd]
              · rw [traceFromDQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc] at h
                have hqs : ∀ q ∈ qs, q.AgreesWith R o' ov' :=
                  fun q hq => h q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hq))))
                have htq : ∀ q ∈ (lookupTileQ R o e.cell).2, q.AgreesWith R o' ov' :=
                  fun q hq => h q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hq))))
                have hrest : ∀ q ∈ (traceFromDQ R o ov ctx e₀ c fuel (cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩)
                    (steps + 1) (e :: path)).2, q.AgreesWith R o' ov' :=
                  fun q hq => h q (List.mem_append.mpr (Or.inr hq))
                have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
                  rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact hqs), hp]
                have htd := lookupTileQ_det R o o' ov' e.cell htq
                have ht' : ¬ OnMirrorLine ⟨e.cell, (lookupTileQ R o' e.cell).1.mate e.side⟩ := by rw [htd]; exact ht
                have hc' : cross ⟨e.cell, (lookupTileQ R o' e.cell).1.mate e.side⟩ ≠ e₀ := by rw [htd]; exact hc
                rw [traceFromDQ_succ_cont R o' ov' ctx e₀ c fuel e steps path qs hl hE hpr hs ht' hc',
                  traceFromDQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc, htd,
                  ih _ (steps + 1) (e :: path) hrest]
    · rw [traceFromDQ_hit R o' ov' ctx e₀ c (fuel + 1) e steps path v hl,
        traceFromDQ_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]

/-- **Finite-footprint determinism.** With the same initial cache, context and fuel, oracles returning the
recorded answers on the recorded questions of one execution give the same result — outcome with its D
witness, observed path, cache — and the same transcript. -/
theorem traceDQ_det (c : CurveCache) (fuel : Nat)
    (h : ∀ q ∈ (traceDQ R o ov ctx c fuel).2, q.AgreesWith R o' ov') :
    traceDQ R o' ov' ctx c fuel = traceDQ R o ov ctx c fuel := by
  have hn : ∀ q ∈ (normaliseQ R o ctx.start).2, q.AgreesWith R o' ov' :=
    fun q hq => h q (List.mem_append.mpr (Or.inl hq))
  have hrest : ∀ q ∈ (traceFromDQ R o ov ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 []).2,
      q.AgreesWith R o' ov' :=
    fun q hq => h q (List.mem_append.mpr (Or.inr hq))
  have hN := normaliseQ_det R o o' ov' ctx.start hn
  show (_, _) = (_, _)
  rw [hN, traceFromDQ_det R o o' ov ov' ctx (normaliseQ R o ctx.start).1 c fuel (normaliseQ R o ctx.start).1 0 [] hrest]

theorem traceD_det (c : CurveCache) (fuel : Nat)
    (h : ∀ q ∈ (traceDQ R o ov ctx c fuel).2, q.AgreesWith R o' ov') :
    traceD R o' ov' ctx c fuel = traceD R o ov ctx c fuel := by
  rw [← traceDQ_fst, ← traceDQ_fst, traceDQ_det R o o' ov ov' ctx c fuel h]

end Determinism

end TurmiteLean.Parity
