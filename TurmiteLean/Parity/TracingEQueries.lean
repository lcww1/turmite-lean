import TurmiteLean.Parity.TracingE
import TurmiteLean.Parity.TracingQueries

/-!
# The query transcript of a contextual trace

The instrumented contextual tracer `traceEQ` records the same two kinds of question as `traceQ`: a rotor
question at a cell off the material (from the step's lookup, and possibly one at the starting cell for the
normalisation, BEFORE the initial probe) and a visitedness question at a cell off dom(N) (from the probe).
The E test asks nothing (`traceFromEQ_E` records the empty transcript). Proved: the instrumented outcome is
the uninstrumented one (`traceEQ_fst`); every recorded rotor question is outside the material and every
visitedness question outside dom(N) (`traceEQ_lawful`); finite-footprint determinism — agreement on the
recorded questions of one execution gives the same outcome and transcript (`traceEQ_det`, `traceE_det`);
and the event bound `transcriptE_length_le`: at most one visitedness and one rotor question per directed
state, plus one rotor question for the normalisation — counting events, not distinct cells (no cache), and
counting the final probe and the closure step like any other state.
-/

namespace TurmiteLean.Parity
open Classical

section Wrappers
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext)

/-- The instrumented contextual trace: the outcome and the transcript, in order. -/
noncomputable def traceFromEQ (e₀ : LatticeHalfEdge) : Nat → LatticeHalfEdge → Nat → TraceOutcomeE × List Query
  | 0, e, steps =>
    if e.cell = ctx.cell ∧ e ≠ e₀ then (.foundDecisionAnchor e ctx.kind.eValue, [])
    else
      match probeQ R ov e.cell e.side with
      | (some v, qs) => (.foundCoreAnchor e.cell e.side v, qs)
      | (none, qs) => (.exhausted e steps, qs)
  | fuel + 1, e, steps =>
    if e.cell = ctx.cell ∧ e ≠ e₀ then (.foundDecisionAnchor e ctx.kind.eValue, [])
    else
      match probeQ R ov e.cell e.side with
      | (some v, qs) => (.foundCoreAnchor e.cell e.side v, qs)
      | (none, qs) =>
        if (traceStepQ R o e).1 = e₀ then (.closedWithoutAnchor, qs ++ (traceStepQ R o e).2)
        else
          ((traceFromEQ e₀ fuel (traceStepQ R o e).1 (steps + 1)).1,
            qs ++ (traceStepQ R o e).2 ++ (traceFromEQ e₀ fuel (traceStepQ R o e).1 (steps + 1)).2)

/-- The public instrumented contextual tracer. -/
noncomputable def traceEQ (fuel : Nat) : TraceOutcomeE × List Query :=
  ((traceFromEQ R o ov ctx (normaliseQ R o ctx.start).1 fuel (normaliseQ R o ctx.start).1 0).1,
    (normaliseQ R o ctx.start).2 ++
      (traceFromEQ R o ov ctx (normaliseQ R o ctx.start).1 fuel (normaliseQ R o ctx.start).1 0).2)

/-! ### Unfolding by cases -/

/-- E recognition asks no question. -/
theorem traceFromEQ_E (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (hE : e.cell = ctx.cell ∧ e ≠ e₀) :
    traceFromEQ R o ov ctx e₀ fuel e steps = (.foundDecisionAnchor e ctx.kind.eValue, []) := by
  have hc : (e.cell = ctx.cell ∧ e ≠ e₀) = True := eq_true hE
  cases fuel <;> simp only [traceFromEQ, hc, ↓reduceIte]

theorem traceFromEQ_found (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (v : Parity)
    (qs : List Query) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (some v, qs)) :
    traceFromEQ R o ov ctx e₀ fuel e steps = (.foundCoreAnchor e.cell e.side v, qs) := by
  cases fuel <;> simp only [traceFromEQ, hE, ↓reduceIte, h]

theorem traceFromEQ_zero_none (e₀ : LatticeHalfEdge) (e : LatticeHalfEdge) (steps : Nat) (qs : List Query)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (none, qs)) :
    traceFromEQ R o ov ctx e₀ 0 e steps = (.exhausted e steps, qs) := by
  simp only [traceFromEQ, hE, ↓reduceIte, h]

theorem traceFromEQ_succ_closed (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (qs : List Query) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (none, qs))
    (hc : (traceStepQ R o e).1 = e₀) :
    traceFromEQ R o ov ctx e₀ (fuel + 1) e steps = (.closedWithoutAnchor, qs ++ (traceStepQ R o e).2) := by
  simp only [traceFromEQ, hE, ↓reduceIte, h, hc]

theorem traceFromEQ_succ_cont (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (qs : List Query) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probeQ R ov e.cell e.side = (none, qs))
    (hc : (traceStepQ R o e).1 ≠ e₀) :
    traceFromEQ R o ov ctx e₀ (fuel + 1) e steps =
      ((traceFromEQ R o ov ctx e₀ fuel (traceStepQ R o e).1 (steps + 1)).1,
        qs ++ (traceStepQ R o e).2 ++ (traceFromEQ R o ov ctx e₀ fuel (traceStepQ R o e).1 (steps + 1)).2) := by
  simp only [traceFromEQ, hE, ↓reduceIte, h, hc]

/-! ### The instrumented tracer computes the tracer -/

theorem traceFromEQ_fst (e₀ : LatticeHalfEdge) : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat),
    (traceFromEQ R o ov ctx e₀ fuel e steps).1 = traceFromE R o ov ctx e₀ fuel e steps := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromEQ_E R o ov ctx e₀ 0 e steps hE, traceFromE_E R o ov ctx e₀ 0 e steps hE]
    · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
      have hp' : probe R ov e.cell e.side = r := by rw [← probeQ_fst, hp]
      cases r with
      | none =>
        rw [traceFromEQ_zero_none R o ov ctx e₀ e steps qs hE hp, traceFromE_zero_none R o ov ctx e₀ e steps hE hp']
      | some v =>
        rw [traceFromEQ_found R o ov ctx e₀ 0 e steps v qs hE hp, traceFromE_found R o ov ctx e₀ 0 e steps v hE hp']
  | succ fuel ih =>
    intro e steps
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromEQ_E R o ov ctx e₀ (fuel + 1) e steps hE, traceFromE_E R o ov ctx e₀ (fuel + 1) e steps hE]
    · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
      have hp' : probe R ov e.cell e.side = r := by rw [← probeQ_fst, hp]
      cases r with
      | none =>
        have hst := traceStepQ_fst R o e
        by_cases hc : (traceStepQ R o e).1 = e₀
        · rw [traceFromEQ_succ_closed R o ov ctx e₀ fuel e steps qs hE hp hc,
            traceFromE_succ_closed R o ov ctx e₀ fuel e steps hE hp' (hst ▸ hc)]
        · rw [traceFromEQ_succ_cont R o ov ctx e₀ fuel e steps qs hE hp hc,
            traceFromE_succ_cont R o ov ctx e₀ fuel e steps hE hp' (hst ▸ hc)]
          show (traceFromEQ R o ov ctx e₀ fuel (traceStepQ R o e).1 (steps + 1)).1 = _
          rw [ih, hst]
      | some v =>
        rw [traceFromEQ_found R o ov ctx e₀ (fuel + 1) e steps v qs hE hp,
          traceFromE_found R o ov ctx e₀ (fuel + 1) e steps v hE hp']

theorem traceEQ_fst (fuel : Nat) : (traceEQ R o ov ctx fuel).1 = traceE R o ov ctx fuel := by
  show (traceFromEQ R o ov ctx (normaliseQ R o ctx.start).1 fuel (normaliseQ R o ctx.start).1 0).1 = _
  rw [traceFromEQ_fst, normaliseQ_fst]
  rfl

/-! ### Every recorded question is lawful -/

theorem traceFromEQ_lawful (e₀ : LatticeHalfEdge) : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat),
    ∀ q ∈ (traceFromEQ R o ov ctx e₀ fuel e steps).2, q.Lawful R := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromEQ_E R o ov ctx e₀ 0 e steps hE]
      intro q hq
      cases hq
    · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
      have hqs : ∀ q ∈ qs, q.Lawful R := by
        have := probeQ_lawful R ov e.cell e.side
        rw [hp] at this
        exact this
      cases r with
      | none => rw [traceFromEQ_zero_none R o ov ctx e₀ e steps qs hE hp]; exact hqs
      | some v => rw [traceFromEQ_found R o ov ctx e₀ 0 e steps v qs hE hp]; exact hqs
  | succ fuel ih =>
    intro e steps
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromEQ_E R o ov ctx e₀ (fuel + 1) e steps hE]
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
        · rw [traceFromEQ_succ_closed R o ov ctx e₀ fuel e steps qs hE hp hc]
          intro q hq
          rcases List.mem_append.mp hq with h | h
          · exact hqs q h
          · exact hstq q h
        · rw [traceFromEQ_succ_cont R o ov ctx e₀ fuel e steps qs hE hp hc]
          intro q hq
          rcases List.mem_append.mp hq with h | h
          · rcases List.mem_append.mp h with h' | h'
            · exact hqs q h'
            · exact hstq q h'
          · exact ih _ _ q h
      | some v =>
        rw [traceFromEQ_found R o ov ctx e₀ (fuel + 1) e steps v qs hE hp]
        exact hqs

/-- **Lawful access.** Every rotor question is at a cell outside the material and every visitedness
question at a cell outside dom(N); E asks nothing. -/
theorem traceEQ_lawful (fuel : Nat) : ∀ q ∈ (traceEQ R o ov ctx fuel).2, q.Lawful R := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact normaliseQ_lawful R o ctx.start q h
  · exact traceFromEQ_lawful R o ov ctx _ fuel _ 0 q h

/-! ### The transcript length counts query events -/

theorem traceFromEQ_length (e₀ : LatticeHalfEdge) : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat),
    (traceFromEQ R o ov ctx e₀ fuel e steps).2.length ≤ 2 * (fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromEQ_E R o ov ctx e₀ 0 e steps hE]
      simp
    · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
      have hqs : qs.length ≤ 1 := by
        have := probeQ_length R ov e.cell e.side
        rw [hp] at this
        exact this
      cases r with
      | none =>
        rw [traceFromEQ_zero_none R o ov ctx e₀ e steps qs hE hp]
        show qs.length ≤ _
        omega
      | some v =>
        rw [traceFromEQ_found R o ov ctx e₀ 0 e steps v qs hE hp]
        show qs.length ≤ _
        omega
  | succ fuel ih =>
    intro e steps
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromEQ_E R o ov ctx e₀ (fuel + 1) e steps hE]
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
        · rw [traceFromEQ_succ_closed R o ov ctx e₀ fuel e steps qs hE hp hc]
          show (qs ++ (traceStepQ R o e).2).length ≤ _
          rw [List.length_append]
          omega
        · rw [traceFromEQ_succ_cont R o ov ctx e₀ fuel e steps qs hE hp hc]
          show (qs ++ (traceStepQ R o e).2 ++ _).length ≤ _
          rw [List.length_append, List.length_append]
          have := ih (traceStepQ R o e).1 (steps + 1)
          omega
      | some v =>
        rw [traceFromEQ_found R o ov ctx e₀ (fuel + 1) e steps v qs hE hp]
        show qs.length ≤ _
        omega

/-- At most two query events per directed state (one visitedness for the probe, one rotor for the step —
the final probed state and the closure step included) plus one rotor event for the normalisation; a bound
on events, not on distinct cells. -/
theorem transcriptE_length_le (fuel : Nat) : (traceEQ R o ov ctx fuel).2.length ≤ 2 * (fuel + 1) + 1 := by
  show ((normaliseQ R o ctx.start).2 ++ _).length ≤ _
  rw [List.length_append]
  have h1 := normaliseQ_length R o ctx.start
  have h2 := traceFromEQ_length R o ov ctx (normaliseQ R o ctx.start).1 fuel (normaliseQ R o ctx.start).1 0
  omega

end Wrappers

/-! ## Finite-footprint determinism -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext)

theorem traceFromEQ_det (e₀ : LatticeHalfEdge) : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat),
    (∀ q ∈ (traceFromEQ R o ov ctx e₀ fuel e steps).2, q.AgreesWith R o' ov') →
    traceFromEQ R o' ov' ctx e₀ fuel e steps = traceFromEQ R o ov ctx e₀ fuel e steps := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps h
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromEQ_E R o' ov' ctx e₀ 0 e steps hE, traceFromEQ_E R o ov ctx e₀ 0 e steps hE]
    · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
      cases r with
      | none =>
        rw [traceFromEQ_zero_none R o ov ctx e₀ e steps qs hE hp] at h
        have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
          rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
        rw [traceFromEQ_zero_none R o' ov' ctx e₀ e steps qs hE hpr,
          traceFromEQ_zero_none R o ov ctx e₀ e steps qs hE hp]
      | some v =>
        rw [traceFromEQ_found R o ov ctx e₀ 0 e steps v qs hE hp] at h
        have hpr : probeQ R ov' e.cell e.side = (some v, qs) := by
          rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
        rw [traceFromEQ_found R o' ov' ctx e₀ 0 e steps v qs hE hpr,
          traceFromEQ_found R o ov ctx e₀ 0 e steps v qs hE hp]
  | succ fuel ih =>
    intro e steps h
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromEQ_E R o' ov' ctx e₀ (fuel + 1) e steps hE, traceFromEQ_E R o ov ctx e₀ (fuel + 1) e steps hE]
    · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
      cases r with
      | some v =>
        rw [traceFromEQ_found R o ov ctx e₀ (fuel + 1) e steps v qs hE hp] at h
        have hpr : probeQ R ov' e.cell e.side = (some v, qs) := by
          rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact h), hp]
        rw [traceFromEQ_found R o' ov' ctx e₀ (fuel + 1) e steps v qs hE hpr,
          traceFromEQ_found R o ov ctx e₀ (fuel + 1) e steps v qs hE hp]
      | none =>
        by_cases hc : (traceStepQ R o e).1 = e₀
        · rw [traceFromEQ_succ_closed R o ov ctx e₀ fuel e steps qs hE hp hc] at h
          have hqs : ∀ q ∈ qs, q.AgreesWith R o' ov' :=
            fun q hq => h q (List.mem_append.mpr (Or.inl hq))
          have hstq : ∀ q ∈ (traceStepQ R o e).2, q.AgreesWith R o' ov' :=
            fun q hq => h q (List.mem_append.mpr (Or.inr hq))
          have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
            rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact hqs), hp]
          have hst := traceStepQ_det R o o' ov' e hstq
          have hc' : (traceStepQ R o' e).1 = e₀ := by rw [hst]; exact hc
          rw [traceFromEQ_succ_closed R o' ov' ctx e₀ fuel e steps qs hE hpr hc',
            traceFromEQ_succ_closed R o ov ctx e₀ fuel e steps qs hE hp hc, hst]
        · rw [traceFromEQ_succ_cont R o ov ctx e₀ fuel e steps qs hE hp hc] at h
          have hqs : ∀ q ∈ qs, q.AgreesWith R o' ov' :=
            fun q hq => h q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hq))))
          have hstq : ∀ q ∈ (traceStepQ R o e).2, q.AgreesWith R o' ov' :=
            fun q hq => h q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hq))))
          have hrest : ∀ q ∈ (traceFromEQ R o ov ctx e₀ fuel (traceStepQ R o e).1 (steps + 1)).2,
              q.AgreesWith R o' ov' :=
            fun q hq => h q (List.mem_append.mpr (Or.inr hq))
          have hpr : probeQ R ov' e.cell e.side = (none, qs) := by
            rw [probeQ_det R o' ov ov' e.cell e.side (by rw [hp]; exact hqs), hp]
          have hst := traceStepQ_det R o o' ov' e hstq
          have hc' : (traceStepQ R o' e).1 ≠ e₀ := by rw [hst]; exact hc
          rw [traceFromEQ_succ_cont R o' ov' ctx e₀ fuel e steps qs hE hpr hc',
            traceFromEQ_succ_cont R o ov ctx e₀ fuel e steps qs hE hp hc, hst,
            ih (traceStepQ R o e).1 (steps + 1) hrest]

/-- **Finite-footprint determinism.** Oracles returning the recorded answers on the recorded questions of
one contextual execution give the same outcome and transcript. -/
theorem traceEQ_det (fuel : Nat) (h : ∀ q ∈ (traceEQ R o ov ctx fuel).2, q.AgreesWith R o' ov') :
    traceEQ R o' ov' ctx fuel = traceEQ R o ov ctx fuel := by
  have hn : ∀ q ∈ (normaliseQ R o ctx.start).2, q.AgreesWith R o' ov' :=
    fun q hq => h q (List.mem_append.mpr (Or.inl hq))
  have hrest : ∀ q ∈ (traceFromEQ R o ov ctx (normaliseQ R o ctx.start).1 fuel (normaliseQ R o ctx.start).1 0).2,
      q.AgreesWith R o' ov' :=
    fun q hq => h q (List.mem_append.mpr (Or.inr hq))
  have hN := normaliseQ_det R o o' ov' ctx.start hn
  show (_, _) = (_, _)
  rw [hN, traceFromEQ_det R o o' ov ov' ctx (normaliseQ R o ctx.start).1 fuel (normaliseQ R o ctx.start).1 0 hrest]

theorem traceE_det (fuel : Nat) (h : ∀ q ∈ (traceEQ R o ov ctx fuel).2, q.AgreesWith R o' ov') :
    traceE R o' ov' ctx fuel = traceE R o ov ctx fuel := by
  rw [← traceEQ_fst, ← traceEQ_fst, traceEQ_det R o o' ov ov' ctx fuel h]

end Determinism

end TurmiteLean.Parity
