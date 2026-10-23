import TurmiteLean.Parity.CompanionTracing

/-!
# Table-driven replay of a curve over captured geometry

A replay traversal over a CAPTURED tile table `g : Cell → Option Tile` — finite data prepared beforehand —
with no record, no oracle and no lookup argument: `replayFrom g e₀ fuel e path` follows the captured tile's
mate and the crossing from the directed state `e` until a positive return to the initial directed state
`e₀` (`.closed`), explicit exhaustion of the fuel (`.exhausted e`), or a state whose cell carries no captured
tile (`.missing e`: the missing-geometry / out-of-domain outcome). Each traversed arc is recorded once as a
`Visit` (the state with the captured tile used for its advance); the closing arrival at `e₀` is not
recorded a second time; nothing is recorded at an exhausted or missing state. Closure compares directed
states: a revisit of the cell of `e₀` through its other arc is a different directed state and continues.

Proved: the case equations; the partial iteration `stepIterT` with its entry-status invariant; path
provenance (`replayFrom_mem`: every recorded visit is a reached directed state with the captured tile of its
cell — recorded-geometry provenance); entry status (`replayFrom_entry`); fuel accounting (`replayFrom_length`,
`replayFrom_exhausted_spec`: an exhausted replay recorded exactly `fuel` visits); the outcome specifications
(`replayFrom_closed_spec`, `replayFrom_missing_spec`); stability of a closed result under larger fuel
(`replayFrom_stable`) and hence equality of any two closed results (`replayFrom_closed_fuel_eq`); and
extensionality in the table (`replayFrom_ext`). The replay is a function of the table and the budget alone:
it asks no question of anything (there is no transcript to keep).
-/

namespace TurmiteLean.Parity
open Classical

/-- One local step of a captured tile table: `none` where no tile is captured. -/
def stepTable (g : Cell → Option Tile) (e : LatticeHalfEdge) : Option LatticeHalfEdge :=
  (g e.cell).map (fun t => cross ⟨e.cell, t.mate e.side⟩)

theorem stepTable_none (g : Cell → Option Tile) (e : LatticeHalfEdge) (h : g e.cell = none) :
    stepTable g e = none := by
  simp only [stepTable, h, Option.map_none]

theorem stepTable_some (g : Cell → Option Tile) (e : LatticeHalfEdge) (t : Tile) (h : g e.cell = some t) :
    stepTable g e = some (cross ⟨e.cell, t.mate e.side⟩) := by
  simp only [stepTable, h, Option.map_some]

/-- A captured step preserves the entry status (mate, then cross). -/
theorem stepTable_entry (g : Cell → Option Tile) (e e' : LatticeHalfEdge) (h : stepTable g e = some e') :
    TruchetOrientation.isEntry e' = TruchetOrientation.isEntry e := by
  cases hg : g e.cell with
  | none =>
    rw [stepTable_none g e hg] at h
    cases h
  | some t =>
    rw [stepTable_some g e t hg] at h
    cases h
    have hint := TruchetOrientation.internal_entry (fun _ => t) e
    rw [TruchetOrientation.cross_entry]
    show (!TruchetOrientation.isEntry (Configuration.internal (fun _ => t) e)) = _
    rw [hint, Bool.not_not]

/-- Iterated captured steps (`none` as soon as a step is missing). -/
def stepIterT (g : Cell → Option Tile) : Nat → LatticeHalfEdge → Option LatticeHalfEdge
  | 0, e => some e
  | n + 1, e =>
    match stepTable g e with
    | some e' => stepIterT g n e'
    | none => none

theorem stepIterT_zero (g : Cell → Option Tile) (e : LatticeHalfEdge) : stepIterT g 0 e = some e := rfl

theorem stepIterT_succ_some (g : Cell → Option Tile) (n : Nat) (e e' : LatticeHalfEdge)
    (h : stepTable g e = some e') : stepIterT g (n + 1) e = stepIterT g n e' := by
  simp only [stepIterT, h]

theorem stepIterT_succ_none (g : Cell → Option Tile) (n : Nat) (e : LatticeHalfEdge) (h : stepTable g e = none) :
    stepIterT g (n + 1) e = none := by
  simp only [stepIterT, h]

theorem stepIterT_entry (g : Cell → Option Tile) : ∀ (n : Nat) (e q : LatticeHalfEdge),
    stepIterT g n e = some q → TruchetOrientation.isEntry q = TruchetOrientation.isEntry e
  | 0, e, q, h => by
    rw [stepIterT_zero] at h
    cases h
    rfl
  | n + 1, e, q, h => by
    cases hs : stepTable g e with
    | none =>
      rw [stepIterT_succ_none g n e hs] at h
      cases h
    | some e' =>
      rw [stepIterT_succ_some g n e e' hs] at h
      rw [stepIterT_entry g n e' q h, stepTable_entry g e e' hs]

/-- The outcomes of a replay. -/
inductive ReplayOutcome where
  /-- A positive return to the initial directed state. -/
  | closed
  /-- The fuel ran out at the directed state `e` (not recorded). -/
  | exhausted (e : LatticeHalfEdge)
  /-- The directed state `e` lies in a cell with no captured tile (missing geometry / out of the carrier;
  not recorded). -/
  | missing (e : LatticeHalfEdge)

/-- The result of a replay: the outcome and the recorded visits, newest first. -/
structure ReplayResult where
  outcome : ReplayOutcome
  path : List Visit

theorem ReplayResult.ext' {r r' : ReplayResult} (h1 : r.outcome = r'.outcome) (h2 : r.path = r'.path) : r = r' := by
  cases r
  cases r'
  cases h1
  cases h2
  rfl

/-- The replay from the directed state `e` with the initial state `e₀` over the captured table `g`. -/
def replayFrom (g : Cell → Option Tile) (e₀ : LatticeHalfEdge) : Nat → LatticeHalfEdge → List Visit → ReplayResult
  | 0, e, path => ⟨.exhausted e, path⟩
  | fuel + 1, e, path =>
    match g e.cell with
    | none => ⟨.missing e, path⟩
    | some t =>
      if cross ⟨e.cell, t.mate e.side⟩ = e₀ then ⟨.closed, ⟨e, t⟩ :: path⟩
      else replayFrom g e₀ fuel (cross ⟨e.cell, t.mate e.side⟩) (⟨e, t⟩ :: path)

/-- The replay of the curve through `e₀` with the given budget. -/
def replay (g : Cell → Option Tile) (e₀ : LatticeHalfEdge) (fuel : Nat) : ReplayResult :=
  replayFrom g e₀ fuel e₀ []

section Cases
variable (g : Cell → Option Tile) (e₀ : LatticeHalfEdge)

theorem replayFrom_zero (e : LatticeHalfEdge) (path : List Visit) : replayFrom g e₀ 0 e path = ⟨.exhausted e, path⟩ := rfl

theorem replayFrom_missing (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (h : g e.cell = none) :
    replayFrom g e₀ (fuel + 1) e path = ⟨.missing e, path⟩ := by
  simp only [replayFrom, h]

theorem replayFrom_closed (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (t : Tile) (h : g e.cell = some t)
    (hc : cross ⟨e.cell, t.mate e.side⟩ = e₀) :
    replayFrom g e₀ (fuel + 1) e path = ⟨.closed, ⟨e, t⟩ :: path⟩ := by
  have hc' : (cross ⟨e.cell, t.mate e.side⟩ = e₀) = True := eq_true hc
  simp only [replayFrom, h, hc', ↓reduceIte]

theorem replayFrom_cont (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (t : Tile) (h : g e.cell = some t)
    (hc : cross ⟨e.cell, t.mate e.side⟩ ≠ e₀) :
    replayFrom g e₀ (fuel + 1) e path = replayFrom g e₀ fuel (cross ⟨e.cell, t.mate e.side⟩) (⟨e, t⟩ :: path) := by
  have hc' : (cross ⟨e.cell, t.mate e.side⟩ = e₀) = False := eq_false hc
  simp only [replayFrom, h, hc', ↓reduceIte]

/-! ### Invariants -/

/-- **Provenance with recorded geometry**: every recorded visit is in the incoming path, or its state is a
reached directed state (an iterate within the fuel) and its tile is the captured tile of that state's cell. -/
theorem replayFrom_mem : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (v : Visit),
    v ∈ (replayFrom g e₀ fuel e path).path →
    v ∈ path ∨ (∃ n, n ≤ fuel ∧ stepIterT g n e = some v.state) ∧ g v.state.cell = some v.tile := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path v hv
    rw [replayFrom_zero] at hv
    exact Or.inl hv
  | succ fuel ih =>
    intro e path v hv
    cases hg : g e.cell with
    | none =>
      rw [replayFrom_missing g e₀ fuel e path hg] at hv
      exact Or.inl hv
    | some t =>
      by_cases hc : cross ⟨e.cell, t.mate e.side⟩ = e₀
      · rw [replayFrom_closed g e₀ fuel e path t hg hc] at hv
        rcases List.mem_cons.mp hv with h | h
        · subst h
          exact Or.inr ⟨⟨0, Nat.zero_le _, rfl⟩, hg⟩
        · exact Or.inl h
      · rw [replayFrom_cont g e₀ fuel e path t hg hc] at hv
        rcases ih _ _ v hv with h | ⟨⟨n, hn, hs⟩, ht⟩
        · rcases List.mem_cons.mp h with h | h
          · subst h
            exact Or.inr ⟨⟨0, Nat.zero_le _, rfl⟩, hg⟩
          · exact Or.inl h
        · refine Or.inr ⟨⟨n + 1, by omega, ?_⟩, ht⟩
          rw [stepIterT_succ_some g n e _ (stepTable_some g e t hg)]
          exact hs

/-- **Entry status**: every recorded state has the entry status of the start. -/
theorem replayFrom_entry (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (v : Visit)
    (hv : v ∈ (replayFrom g e₀ fuel e path).path) :
    v ∈ path ∨ TruchetOrientation.isEntry v.state = TruchetOrientation.isEntry e := by
  rcases replayFrom_mem g e₀ fuel e path v hv with h | ⟨⟨n, _, hs⟩, _⟩
  · exact Or.inl h
  · exact Or.inr (stepIterT_entry g n e v.state hs)

/-- **Fuel accounting**: the recorded segment has at most `fuel` visits. -/
theorem replayFrom_length : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit),
    ∃ l, (replayFrom g e₀ fuel e path).path = l ++ path ∧ l.length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path
    exact ⟨[], by rw [replayFrom_zero]; rfl, Nat.le_refl 0⟩
  | succ fuel ih =>
    intro e path
    cases hg : g e.cell with
    | none =>
      rw [replayFrom_missing g e₀ fuel e path hg]
      exact ⟨[], rfl, Nat.zero_le _⟩
    | some t =>
      by_cases hc : cross ⟨e.cell, t.mate e.side⟩ = e₀
      · rw [replayFrom_closed g e₀ fuel e path t hg hc]
        exact ⟨[⟨e, t⟩], rfl, by simp⟩
      · rw [replayFrom_cont g e₀ fuel e path t hg hc]
        obtain ⟨l, hl, hlen⟩ := ih _ (⟨e, t⟩ :: path)
        refine ⟨l ++ [⟨e, t⟩], ?_, ?_⟩
        · rw [hl, List.append_assoc]
          rfl
        · rw [List.length_append]
          simp only [List.length_singleton]
          omega

/-- **An exhausted replay is explicitly partial**: the reported state is the `fuel`-th iterate and exactly
`fuel` visits were recorded. -/
theorem replayFrom_exhausted_spec : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (e' : LatticeHalfEdge),
    (replayFrom g e₀ fuel e path).outcome = .exhausted e' →
    stepIterT g fuel e = some e' ∧ (replayFrom g e₀ fuel e path).path.length = path.length + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path e' h
    rw [replayFrom_zero] at h ⊢
    cases h
    exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    intro e path e' h
    cases hg : g e.cell with
    | none =>
      rw [replayFrom_missing g e₀ fuel e path hg] at h
      cases h
    | some t =>
      by_cases hc : cross ⟨e.cell, t.mate e.side⟩ = e₀
      · rw [replayFrom_closed g e₀ fuel e path t hg hc] at h
        cases h
      · rw [replayFrom_cont g e₀ fuel e path t hg hc] at h ⊢
        obtain ⟨hs, hl⟩ := ih _ (⟨e, t⟩ :: path) e' h
        refine ⟨?_, ?_⟩
        · rw [stepIterT_succ_some g fuel e _ (stepTable_some g e t hg)]
          exact hs
        · rw [hl, List.length_cons]
          omega

/-- **A missing outcome names a reached state with no captured tile.** -/
theorem replayFrom_missing_spec : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (e' : LatticeHalfEdge),
    (replayFrom g e₀ fuel e path).outcome = .missing e' →
    g e'.cell = none ∧ ∃ n, n ≤ fuel ∧ stepIterT g n e = some e' := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path e' h
    rw [replayFrom_zero] at h
    cases h
  | succ fuel ih =>
    intro e path e' h
    cases hg : g e.cell with
    | none =>
      rw [replayFrom_missing g e₀ fuel e path hg] at h
      cases h
      exact ⟨hg, 0, Nat.zero_le _, rfl⟩
    | some t =>
      by_cases hc : cross ⟨e.cell, t.mate e.side⟩ = e₀
      · rw [replayFrom_closed g e₀ fuel e path t hg hc] at h
        cases h
      · rw [replayFrom_cont g e₀ fuel e path t hg hc] at h
        obtain ⟨hn, n, hnf, hs⟩ := ih _ (⟨e, t⟩ :: path) e' h
        refine ⟨hn, n + 1, by omega, ?_⟩
        rw [stepIterT_succ_some g n e _ (stepTable_some g e t hg)]
        exact hs

/-- **A closed replay** recorded a visit whose captured step is the initial state. -/
theorem replayFrom_closed_spec : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit),
    (replayFrom g e₀ fuel e path).outcome = .closed →
    ∃ v ∈ (replayFrom g e₀ fuel e path).path, g v.state.cell = some v.tile ∧
      cross ⟨v.state.cell, v.tile.mate v.state.side⟩ = e₀ := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path h
    rw [replayFrom_zero] at h
    cases h
  | succ fuel ih =>
    intro e path h
    cases hg : g e.cell with
    | none =>
      rw [replayFrom_missing g e₀ fuel e path hg] at h
      cases h
    | some t =>
      by_cases hc : cross ⟨e.cell, t.mate e.side⟩ = e₀
      · rw [replayFrom_closed g e₀ fuel e path t hg hc]
        exact ⟨⟨e, t⟩, List.mem_cons_self .., hg, hc⟩
      · rw [replayFrom_cont g e₀ fuel e path t hg hc] at h ⊢
        exact ih _ _ h

/-- **Stability**: a closed replay is reproduced verbatim at any larger fuel. -/
theorem replayFrom_stable : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (fuel' : Nat), fuel ≤ fuel' →
    (replayFrom g e₀ fuel e path).outcome = .closed →
    replayFrom g e₀ fuel' e path = replayFrom g e₀ fuel e path := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path fuel' _ h
    rw [replayFrom_zero] at h
    cases h
  | succ fuel ih =>
    intro e path fuel' hle h
    cases fuel' with
    | zero => exact absurd hle (by omega)
    | succ f' =>
    cases hg : g e.cell with
    | none =>
      rw [replayFrom_missing g e₀ fuel e path hg] at h
      cases h
    | some t =>
      by_cases hc : cross ⟨e.cell, t.mate e.side⟩ = e₀
      · rw [replayFrom_closed g e₀ fuel e path t hg hc, replayFrom_closed g e₀ f' e path t hg hc]
      · rw [replayFrom_cont g e₀ fuel e path t hg hc] at h
        rw [replayFrom_cont g e₀ fuel e path t hg hc, replayFrom_cont g e₀ f' e path t hg hc]
        exact ih _ _ f' (by omega) h

/-- Two closed replays of the same start, at any budgets, are the same result. -/
theorem replayFrom_closed_fuel_eq (fuel fuel' : Nat) (e : LatticeHalfEdge) (path : List Visit)
    (h : (replayFrom g e₀ fuel e path).outcome = .closed) (h' : (replayFrom g e₀ fuel' e path).outcome = .closed) :
    replayFrom g e₀ fuel e path = replayFrom g e₀ fuel' e path := by
  rcases Nat.le_total fuel fuel' with hle | hle
  · exact (replayFrom_stable g e₀ fuel e path fuel' hle h).symm
  · exact replayFrom_stable g e₀ fuel' e path fuel hle h'

end Cases

/-- **Extensionality in the table**: pointwise equal captured tables replay identically. -/
theorem replayFrom_ext (g g' : Cell → Option Tile) (hg : ∀ x, g x = g' x) (e₀ : LatticeHalfEdge) (fuel : Nat)
    (e : LatticeHalfEdge) (path : List Visit) : replayFrom g e₀ fuel e path = replayFrom g' e₀ fuel e path := by
  have : g = g' := funext hg
  rw [this]

theorem replay_ext (g g' : Cell → Option Tile) (hg : ∀ x, g x = g' x) (e₀ : LatticeHalfEdge) (fuel : Nat) :
    replay g e₀ fuel = replay g' e₀ fuel :=
  replayFrom_ext g g' hg e₀ fuel e₀ []

end TurmiteLean.Parity
