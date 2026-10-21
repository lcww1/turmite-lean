import TurmiteLean.Parity.TracingC

/-!
# The observed path is the reverse of the visited directed prefix

`visitedPrefix T e t = [e, Q e, …, Q^t e]` is the directed prefix of length t + 1 from `e` in the tiling `T`
(`visitedPrefix_mem`, `visitedPrefix_length`, `visitedPrefix_eq_map`). `traceFromC_path_exact` identifies
the recorded path of the cache-aware tracer EXACTLY: it is the reverse of the visited prefix from the
starting state up to the last probed state (its terminal state at the head), appended to the incoming path;
for the public tracer, `traceC_path_exact`: the reverse of the prefix from the normalised start. The terminal
index t ≤ fuel is tied to the outcome: a cache hit or an E outcome at `Q^t e₀`, a core anchor at the
half-edge `Q^t e₀`, exhaustion at `Q^fuel e₀` with t = fuel (the final probe of the state at which the fuel
ran out is recorded), and closure with `Q^(t+1) e₀ = e₀` and t + 1 ≤ fuel — the closing advance from the
last probed state back to the start is not a recorded state. The path length is t + 1
(`traceC_path_length_exact`). For a closed trace at an actual return (`traceC_closed_path_covers`), the
recorded path contains every entry representative of the component: closure gives t + 1 ≥ the minimal
period (an operational return to the start) and coverage gives every entry half-edge within one period —
nothing is manufactured from semantic membership. Closure still supplies no label.
-/

namespace TurmiteLean.Parity
open Classical

/-- The directed prefix [e, Q e, …, Q^t e]. -/
def visitedPrefix (T : Configuration) : LatticeHalfEdge → Nat → List LatticeHalfEdge
  | e, 0 => [e]
  | e, t + 1 => e :: visitedPrefix T (T.curveGraph.Q e) t

theorem visitedPrefix_zero (T : Configuration) (e : LatticeHalfEdge) : visitedPrefix T e 0 = [e] := rfl

theorem visitedPrefix_succ (T : Configuration) (e : LatticeHalfEdge) (t : Nat) :
    visitedPrefix T e (t + 1) = e :: visitedPrefix T (T.curveGraph.Q e) t := rfl

theorem visitedPrefix_length (T : Configuration) : ∀ (e : LatticeHalfEdge) (t : Nat),
    (visitedPrefix T e t).length = t + 1
  | _, 0 => rfl
  | e, t + 1 => by
    rw [visitedPrefix_succ, List.length_cons, visitedPrefix_length T _ t]

/-- Membership: the states Q^n e for n ≤ t. -/
theorem visitedPrefix_mem (T : Configuration) : ∀ (e : LatticeHalfEdge) (t : Nat) (k : LatticeHalfEdge),
    k ∈ visitedPrefix T e t ↔ ∃ n, n ≤ t ∧ T.curveGraph.power n e = k
  | e, 0, k => by
    rw [visitedPrefix_zero, List.mem_singleton]
    constructor
    · intro h
      exact ⟨0, Nat.le_refl 0, h.symm⟩
    · rintro ⟨n, hn, hk⟩
      have h0 : n = 0 := by omega
      subst h0
      exact hk.symm
  | e, t + 1, k => by
    rw [visitedPrefix_succ, List.mem_cons, visitedPrefix_mem T _ t k]
    constructor
    · rintro (h | ⟨n, hn, hk⟩)
      · exact ⟨0, by omega, h.symm⟩
      · refine ⟨n + 1, by omega, ?_⟩
        rw [T.curveGraph.power_succ_right]
        exact hk
    · rintro ⟨n, hn, hk⟩
      cases n with
      | zero => exact Or.inl hk.symm
      | succ n =>
        right
        refine ⟨n, by omega, ?_⟩
        rw [T.curveGraph.power_succ_right] at hk
        exact hk

/-- The prefix in index order: the n-th state is Q^n e. -/
theorem visitedPrefix_eq_map (T : Configuration) : ∀ (e : LatticeHalfEdge) (t : Nat),
    visitedPrefix T e t = (List.range (t + 1)).map (fun n => T.curveGraph.power n e)
  | e, 0 => rfl
  | e, t + 1 => by
    rw [visitedPrefix_succ, visitedPrefix_eq_map T _ t, List.range_succ_eq_map (n := t + 1), List.map_cons,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro n _
    show T.curveGraph.power n (T.curveGraph.Q e) = T.curveGraph.power (n + 1) e
    rw [T.curveGraph.power_succ_right]

theorem visitedPrefix_succ_reverse (T : Configuration) (e : LatticeHalfEdge) (t : Nat)
    (path : List LatticeHalfEdge) :
    (visitedPrefix T e (t + 1)).reverse ++ path =
      (visitedPrefix T (T.curveGraph.Q e) t).reverse ++ (e :: path) := by
  rw [visitedPrefix_succ, List.reverse_cons, List.append_assoc]
  rfl

/-- The terminal relation of an outcome to the index of the last probed state. -/
def TerminalAt (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (e₀ : LatticeHalfEdge)
    (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) : TraceOutcomeC → Nat → Prop
  | .cacheHit e' _, t => e' = (lookupTiling R o).curveGraph.power t e
  | .foundDecisionAnchor e' _, t => e' = (lookupTiling R o).curveGraph.power t e
  | .foundCoreAnchor w k _, t => (⟨w, k⟩ : LatticeHalfEdge) = (lookupTiling R o).curveGraph.power t e
  | .exhausted e' s, t => e' = (lookupTiling R o).curveGraph.power t e ∧ t = fuel ∧ s = steps + fuel
  | .closedWithoutAnchor, t => (lookupTiling R o).curveGraph.power (t + 1) e = e₀ ∧ t + 1 ≤ fuel

section Exact
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge) (c : CurveCache)

/-- **The exact path.** The recorded path is the reverse of the visited prefix up to the last probed state,
appended to the incoming path, with the terminal relation of the outcome. -/
theorem traceFromC_path_exact : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    ∃ t, t ≤ fuel ∧
      (traceFromC R o ov ctx e₀ c fuel e steps path).path = (visitedPrefix (lookupTiling R o) e t).reverse ++ path ∧
      TerminalAt R o e₀ fuel e steps (traceFromC R o ov ctx e₀ c fuel e steps path).outcome t := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    refine ⟨0, Nat.le_refl 0, ?_⟩
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c 0 e steps path hl hE]
        exact ⟨rfl, rfl⟩
      · rcases hp : probe R ov e.cell e.side with _ | v'
        · rw [traceFromC_zero_none R o ov ctx e₀ c e steps path hl hE hp]
          exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [traceFromC_found R o ov ctx e₀ c 0 e steps path v' hl hE hp]
          exact ⟨rfl, rfl⟩
    · rw [traceFromC_hit R o ov ctx e₀ c 0 e steps path v hl]
      exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · refine ⟨0, by omega, ?_⟩
        rw [traceFromC_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
        exact ⟨rfl, rfl⟩
      · rcases hp : probe R ov e.cell e.side with _ | v'
        · by_cases hc : traceStep R o e = e₀
          · refine ⟨0, by omega, ?_⟩
            rw [traceFromC_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hc]
            exact ⟨rfl, hc, by omega⟩
          · rw [traceFromC_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hc]
            obtain ⟨t, ht, hpath, hterm⟩ := ih (traceStep R o e) (steps + 1) (e :: path)
            refine ⟨t + 1, by omega, ?_, ?_⟩
            · rw [hpath, visitedPrefix_succ_reverse]
              rfl
            · -- transport the terminal relation through Q
              unfold TerminalAt at hterm ⊢
              cases hout : (traceFromC R o ov ctx e₀ c fuel (traceStep R o e) (steps + 1) (e :: path)).outcome with
              | cacheHit e' v' =>
                rw [hout] at hterm
                show e' = (lookupTiling R o).curveGraph.power (t + 1) e
                rw [(lookupTiling R o).curveGraph.power_succ_right]
                exact hterm
              | foundDecisionAnchor e' v' =>
                rw [hout] at hterm
                show e' = (lookupTiling R o).curveGraph.power (t + 1) e
                rw [(lookupTiling R o).curveGraph.power_succ_right]
                exact hterm
              | foundCoreAnchor w k v' =>
                rw [hout] at hterm
                show (⟨w, k⟩ : LatticeHalfEdge) = (lookupTiling R o).curveGraph.power (t + 1) e
                rw [(lookupTiling R o).curveGraph.power_succ_right]
                exact hterm
              | exhausted e' s =>
                rw [hout] at hterm
                obtain ⟨h1, h2, h3⟩ := hterm
                show e' = (lookupTiling R o).curveGraph.power (t + 1) e ∧ t + 1 = fuel + 1 ∧ s = steps + (fuel + 1)
                refine ⟨?_, by omega, by omega⟩
                rw [(lookupTiling R o).curveGraph.power_succ_right]
                exact h1
              | closedWithoutAnchor =>
                rw [hout] at hterm
                obtain ⟨h1, h2⟩ := hterm
                show (lookupTiling R o).curveGraph.power (t + 1 + 1) e = e₀ ∧ t + 1 + 1 ≤ fuel + 1
                refine ⟨?_, by omega⟩
                rw [(lookupTiling R o).curveGraph.power_succ_right]
                exact h1
        · refine ⟨0, by omega, ?_⟩
          rw [traceFromC_found R o ov ctx e₀ c (fuel + 1) e steps path v' hl hE hp]
          exact ⟨rfl, rfl⟩
    · refine ⟨0, by omega, ?_⟩
      rw [traceFromC_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]
      exact ⟨rfl, rfl⟩

/-- The public tracer's path: the reverse of the visited prefix from the normalised start. -/
theorem traceC_path_exact (fuel : Nat) :
    ∃ t, t ≤ fuel ∧
      (traceC R o ov ctx c fuel).path = (visitedPrefix (lookupTiling R o) (normalise R o ctx.start) t).reverse ∧
      TerminalAt R o (normalise R o ctx.start) fuel (normalise R o ctx.start) 0 (traceC R o ov ctx c fuel).outcome t := by
  obtain ⟨t, ht, hpath, hterm⟩ :=
    traceFromC_path_exact R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 []
  refine ⟨t, ht, ?_, hterm⟩
  rw [← List.append_nil ((visitedPrefix (lookupTiling R o) (normalise R o ctx.start) t).reverse)]
  exact hpath

/-- The recorded path has exactly t + 1 states, t the terminal index. -/
theorem traceC_path_length_exact (fuel : Nat) :
    ∃ t, t ≤ fuel ∧ (traceC R o ov ctx c fuel).path.length = t + 1 ∧
      TerminalAt R o (normalise R o ctx.start) fuel (normalise R o ctx.start) 0 (traceC R o ov ctx c fuel).outcome t := by
  obtain ⟨t, ht, hpath, hterm⟩ := traceC_path_exact R o ov ctx c fuel
  refine ⟨t, ht, ?_, hterm⟩
  rw [hpath, List.length_reverse, visitedPrefix_length]

end Exact

/-- **Closed traces record every entry representative of the component.** At an actual return, with correct
oracles, a closed cache-aware trace has probed Q^0 e₀, …, Q^t e₀ with Q^(t+1) e₀ = e₀, so t + 1 is a positive
period, at least the minimal one; every entry half-edge of the component is Q^n e₀ for some n < the minimal
period, hence is in the recorded path. -/
theorem traceC_closed_path_covers {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true)
    (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) : q ∈ (traceC R o ov ctx c fuel).path := by
  obtain ⟨t, _, hpath, hterm⟩ := traceC_path_exact R o ov ctx c fuel
  rw [h] at hterm
  obtain ⟨hper, _⟩ := hterm
  rw [lookupTiling_eq hR hb o ho] at hper hpath
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o ctx.start)
  have hLt : L.length ≤ t + 1 := L.length_le (t + 1) (by omega) hper
  have hq' : (tiling (lapIter i σ₀)).CurveConnected (normalise R o ctx.start) q :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm (normalise_connected_actual hR hb o ho ctx.start)) hconn
  obtain ⟨n, hn, hnq⟩ := (L.entry_iff (normalise_entry R o ctx.start) q hq).mp hq'
  rw [hpath, List.mem_reverse, visitedPrefix_mem]
  exact ⟨n, by omega, hnq⟩

end TurmiteLean.Parity
