import TurmiteLean.Parity.PrefixPresentation

/-!
# The bounded traversal of the next origin curve on stored geometry

`stepOpt R D e`: the local frozen step at the directed state `e` on the T_{i+2} geometry recovered from the
record — the tile `Tile.ofRotor (oddColour e.cell) r` of the recovered rotor `r = R.recoverRotor2 e.cell`
(K1 with the F0/F1 time reconciliation), exit through its mate, cross to the neighbour — restricted to the
presented domain `D`: `none` off the presented domain, and `none` where no rotor is recoverable. No oracle,
no fallback and no replacement tile exist: a missing rotor is a failure outcome.

`traverseFrom R D e₀ fuel e path` is the bounded traversal from `e` with the initial state `e₀`: at fuel 0 it
is `exhausted e`; otherwise, if `e.cell ∉ D` it is `offDomain e`; else if no rotor is recoverable it is
`missingGeometry e`; else it advances, and if the advanced state equals `e₀` it is `closed`, otherwise it
continues with one unit of fuel less. Closure is a positive return to the initial DIRECTED state: a cell
re-entered through its other arc is a different state and never closes. Every traversed state is recorded
once, newest first; the repeated closing state is not recorded, so a closed path is one directed period.
`reconstructGamma R D` starts from the census `axisEdge` with the presentation-derived budget.

Proved (operational, no hypothesis on the record): the case equations; `stepIter` provenance — every recorded
state is reached from the start by at most `fuel` successful steps (`traverseFrom_mem`); the incoming path is
kept and at most `fuel + 1` states are added (`traverseFrom_path_length`); entry status is preserved by every
step (`stepOpt_entry`, `stepIter_entry`); the outcome specifications (`closed_spec`, `exhausted_spec`,
`offDomain_spec`, `missing_spec`); stability of a closed outcome under more fuel (`traverseFrom_stable`);
dependence on the presentation through membership only (`traverseFrom_mem_ext`), and equality of two closed
reconstructions over presentations with equal membership (`reconstruct_eq_of_closed`).
-/

namespace TurmiteLean.Parity
open Classical

/-- The local step on the recovered T_{i+2} geometry, restricted to the presented domain. -/
noncomputable def stepOpt (R : StoredArcState) (D : List Cell) (e : LatticeHalfEdge) : Option LatticeHalfEdge :=
  if e.cell ∈ D then
    (R.recoverRotor2 e.cell).map (fun r => cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩)
  else none

theorem stepOpt_off (R : StoredArcState) (D : List Cell) (e : LatticeHalfEdge) (h : e.cell ∉ D) :
    stepOpt R D e = none := by
  have h' : (e.cell ∈ D) = False := eq_false h
  simp only [stepOpt, h', ↓reduceIte]

theorem stepOpt_missing (R : StoredArcState) (D : List Cell) (e : LatticeHalfEdge) (h : e.cell ∈ D)
    (hr : R.recoverRotor2 e.cell = none) : stepOpt R D e = none := by
  have h' : (e.cell ∈ D) = True := eq_true h
  simp only [stepOpt, h', ↓reduceIte, hr, Option.map_none]

theorem stepOpt_some (R : StoredArcState) (D : List Cell) (e : LatticeHalfEdge) (h : e.cell ∈ D) (r : Rotor)
    (hr : R.recoverRotor2 e.cell = some r) :
    stepOpt R D e = some (cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩) := by
  have h' : (e.cell ∈ D) = True := eq_true h
  simp only [stepOpt, h', ↓reduceIte, hr, Option.map_some]

/-- A successful step preserves entry status (exit through the tile mate, then cross). -/
theorem stepOpt_entry (R : StoredArcState) (D : List Cell) (e e' : LatticeHalfEdge) (h : stepOpt R D e = some e') :
    TruchetOrientation.isEntry e' = TruchetOrientation.isEntry e := by
  by_cases hD : e.cell ∈ D
  · cases hr : R.recoverRotor2 e.cell with
    | none =>
      rw [stepOpt_missing R D e hD hr] at h
      cases h
    | some r =>
      rw [stepOpt_some R D e hD r hr] at h
      cases h
      have hint := TruchetOrientation.internal_entry (fun _ => Tile.ofRotor (oddColour e.cell) r) e
      rw [TruchetOrientation.cross_entry]
      show (!TruchetOrientation.isEntry (Configuration.internal (fun _ => Tile.ofRotor (oddColour e.cell) r) e)) = _
      rw [hint, Bool.not_not]
  · rw [stepOpt_off R D e hD] at h
    cases h

/-- Iterated successful steps. -/
noncomputable def stepIter (R : StoredArcState) (D : List Cell) : Nat → LatticeHalfEdge → Option LatticeHalfEdge
  | 0, e => some e
  | n + 1, e =>
    match stepOpt R D e with
    | some e' => stepIter R D n e'
    | none => none

theorem stepIter_zero (R : StoredArcState) (D : List Cell) (e : LatticeHalfEdge) : stepIter R D 0 e = some e := rfl

theorem stepIter_succ_some (R : StoredArcState) (D : List Cell) (n : Nat) (e e' : LatticeHalfEdge)
    (h : stepOpt R D e = some e') : stepIter R D (n + 1) e = stepIter R D n e' := by
  simp only [stepIter, h]

theorem stepIter_succ_none (R : StoredArcState) (D : List Cell) (n : Nat) (e : LatticeHalfEdge)
    (h : stepOpt R D e = none) : stepIter R D (n + 1) e = none := by
  simp only [stepIter, h]

theorem stepIter_entry (R : StoredArcState) (D : List Cell) : ∀ (n : Nat) (e q : LatticeHalfEdge),
    stepIter R D n e = some q → TruchetOrientation.isEntry q = TruchetOrientation.isEntry e
  | 0, e, q, h => by
    rw [stepIter_zero] at h
    cases h
    rfl
  | n + 1, e, q, h => by
    cases hs : stepOpt R D e with
    | none =>
      rw [stepIter_succ_none R D n e hs] at h
      cases h
    | some e' =>
      rw [stepIter_succ_some R D n e e' hs] at h
      rw [stepIter_entry R D n e' q h, stepOpt_entry R D e e' hs]

/-! ## The traversal -/

/-- The outcomes: a positive return to the initial directed state; the budget spent at a state; a state
outside the presented domain; a presented state without a recoverable rotor. -/
inductive PrefixOutcome where
  | closed
  | exhausted (e : LatticeHalfEdge)
  | offDomain (e : LatticeHalfEdge)
  | missingGeometry (e : LatticeHalfEdge)

/-- The result: the outcome and the recorded directed states, newest first. -/
structure PrefixResult where
  outcome : PrefixOutcome
  path : List LatticeHalfEdge

/-- The bounded traversal. -/
noncomputable def traverseFrom (R : StoredArcState) (D : List Cell) (e₀ : LatticeHalfEdge) :
    Nat → LatticeHalfEdge → List LatticeHalfEdge → PrefixResult
  | 0, e, path => ⟨.exhausted e, e :: path⟩
  | fuel + 1, e, path =>
    if e.cell ∈ D then
      match R.recoverRotor2 e.cell with
      | none => ⟨.missingGeometry e, e :: path⟩
      | some r =>
        if cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀ then ⟨.closed, e :: path⟩
        else traverseFrom R D e₀ fuel (cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩) (e :: path)
    else ⟨.offDomain e, e :: path⟩

/-- **The reconstruction of the next origin curve**: from the census `axisEdge`, with the presentation-derived
budget. -/
noncomputable def reconstructGamma (R : StoredArcState) (D : List Cell) : PrefixResult :=
  traverseFrom R D axisEdge (budget D) axisEdge []

section Cases
variable (R : StoredArcState) (D : List Cell) (e₀ : LatticeHalfEdge)

theorem traverseFrom_zero (e : LatticeHalfEdge) (path : List LatticeHalfEdge) :
    traverseFrom R D e₀ 0 e path = ⟨.exhausted e, e :: path⟩ := rfl

theorem traverseFrom_off (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge) (h : e.cell ∉ D) :
    traverseFrom R D e₀ (fuel + 1) e path = ⟨.offDomain e, e :: path⟩ := by
  have h' : (e.cell ∈ D) = False := eq_false h
  simp only [traverseFrom, h', ↓reduceIte]

theorem traverseFrom_missing (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge) (h : e.cell ∈ D)
    (hr : R.recoverRotor2 e.cell = none) :
    traverseFrom R D e₀ (fuel + 1) e path = ⟨.missingGeometry e, e :: path⟩ := by
  have h' : (e.cell ∈ D) = True := eq_true h
  simp only [traverseFrom, h', ↓reduceIte, hr]

theorem traverseFrom_closed (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge) (h : e.cell ∈ D)
    (r : Rotor) (hr : R.recoverRotor2 e.cell = some r)
    (hc : cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀) :
    traverseFrom R D e₀ (fuel + 1) e path = ⟨.closed, e :: path⟩ := by
  have h' : (e.cell ∈ D) = True := eq_true h
  have hc' : (cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀) = True := eq_true hc
  simp only [traverseFrom, h', ↓reduceIte, hr, hc']

theorem traverseFrom_cont (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge) (h : e.cell ∈ D)
    (r : Rotor) (hr : R.recoverRotor2 e.cell = some r)
    (hc : cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ ≠ e₀) :
    traverseFrom R D e₀ (fuel + 1) e path =
      traverseFrom R D e₀ fuel (cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩) (e :: path) := by
  have h' : (e.cell ∈ D) = True := eq_true h
  have hc' : (cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀) = False := eq_false hc
  simp only [traverseFrom, h', ↓reduceIte, hr, hc']

/-! ### Provenance, fuel accounting and the outcome specifications -/

/-- Every recorded state is an incoming one or is reached from the start by at most `fuel` successful steps. -/
theorem traverseFrom_mem : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge) (q : LatticeHalfEdge),
    q ∈ (traverseFrom R D e₀ fuel e path).path → q ∈ path ∨ ∃ n, n ≤ fuel ∧ stepIter R D n e = some q := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path q hq
    rw [traverseFrom_zero] at hq
    rcases List.mem_cons.mp hq with h | h
    · exact Or.inr ⟨0, Nat.le_refl 0, by rw [stepIter_zero, h]⟩
    · exact Or.inl h
  | succ fuel ih =>
    intro e path q hq
    have hcons : q ∈ e :: path → q ∈ path ∨ ∃ n, n ≤ fuel + 1 ∧ stepIter R D n e = some q := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact Or.inr ⟨0, Nat.zero_le _, by rw [stepIter_zero, h]⟩
      · exact Or.inl h
    by_cases hD : e.cell ∈ D
    · cases hr : R.recoverRotor2 e.cell with
      | none =>
        rw [traverseFrom_missing R D e₀ fuel e path hD hr] at hq
        exact hcons hq
      | some r =>
        by_cases hc : cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀
        · rw [traverseFrom_closed R D e₀ fuel e path hD r hr hc] at hq
          exact hcons hq
        · rw [traverseFrom_cont R D e₀ fuel e path hD r hr hc] at hq
          rcases ih _ (e :: path) q hq with h | ⟨n, hn, hs⟩
          · exact hcons h
          · refine Or.inr ⟨n + 1, by omega, ?_⟩
            rw [stepIter_succ_some R D n e _ (stepOpt_some R D e hD r hr)]
            exact hs
    · rw [traverseFrom_off R D e₀ fuel e path hD] at hq
      exact hcons hq

/-- The incoming path is kept, and at most `fuel + 1` states are added. -/
theorem traverseFrom_path_length : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge),
    (∃ l, (traverseFrom R D e₀ fuel e path).path = l ++ path ∧ 0 < l.length ∧ l.length ≤ fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path
    exact ⟨[e], rfl, Nat.one_pos, Nat.le_refl 1⟩
  | succ fuel ih =>
    intro e path
    by_cases hD : e.cell ∈ D
    · cases hr : R.recoverRotor2 e.cell with
      | none =>
        rw [traverseFrom_missing R D e₀ fuel e path hD hr]
        exact ⟨[e], rfl, Nat.one_pos, by simp⟩
      | some r =>
        by_cases hc : cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀
        · rw [traverseFrom_closed R D e₀ fuel e path hD r hr hc]
          exact ⟨[e], rfl, Nat.one_pos, by simp⟩
        · rw [traverseFrom_cont R D e₀ fuel e path hD r hr hc]
          obtain ⟨l, hl, hpos, hlen⟩ := ih _ (e :: path)
          refine ⟨l ++ [e], ?_, ?_, ?_⟩
          · rw [hl, List.append_assoc]
            rfl
          · rw [List.length_append]; omega
          · rw [List.length_append]; simp only [List.length_singleton]; omega
    · rw [traverseFrom_off R D e₀ fuel e path hD]
      exact ⟨[e], rfl, Nat.one_pos, by simp⟩

/-- A closed traversal recorded a state whose step is the initial state. -/
theorem closed_spec : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge),
    (traverseFrom R D e₀ fuel e path).outcome = .closed →
    ∃ e', e' ∈ (traverseFrom R D e₀ fuel e path).path ∧ stepOpt R D e' = some e₀ := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path h
    rw [traverseFrom_zero] at h
    cases h
  | succ fuel ih =>
    intro e path h
    by_cases hD : e.cell ∈ D
    · cases hr : R.recoverRotor2 e.cell with
      | none =>
        rw [traverseFrom_missing R D e₀ fuel e path hD hr] at h
        cases h
      | some r =>
        by_cases hc : cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀
        · rw [traverseFrom_closed R D e₀ fuel e path hD r hr hc]
          exact ⟨e, List.mem_cons_self .., by rw [stepOpt_some R D e hD r hr, hc]⟩
        · rw [traverseFrom_cont R D e₀ fuel e path hD r hr hc] at h ⊢
          exact ih _ (e :: path) h
    · rw [traverseFrom_off R D e₀ fuel e path hD] at h
      cases h

/-- Exhaustion records the state at which the budget ran out; exactly `fuel + 1` states were added. -/
theorem exhausted_spec : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge) (e' : LatticeHalfEdge),
    (traverseFrom R D e₀ fuel e path).outcome = .exhausted e' →
    e' ∈ (traverseFrom R D e₀ fuel e path).path ∧
      (traverseFrom R D e₀ fuel e path).path.length = path.length + fuel + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path e' h
    rw [traverseFrom_zero] at h ⊢
    cases h
    exact ⟨List.mem_cons_self .., by simp⟩
  | succ fuel ih =>
    intro e path e' h
    by_cases hD : e.cell ∈ D
    · cases hr : R.recoverRotor2 e.cell with
      | none =>
        rw [traverseFrom_missing R D e₀ fuel e path hD hr] at h
        cases h
      | some r =>
        by_cases hc : cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀
        · rw [traverseFrom_closed R D e₀ fuel e path hD r hr hc] at h
          cases h
        · rw [traverseFrom_cont R D e₀ fuel e path hD r hr hc] at h ⊢
          obtain ⟨h1, h2⟩ := ih _ (e :: path) e' h
          refine ⟨h1, ?_⟩
          rw [h2, List.length_cons]
          omega
    · rw [traverseFrom_off R D e₀ fuel e path hD] at h
      cases h

/-- A domain failure records a state outside the presented domain. -/
theorem offDomain_spec : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge) (e' : LatticeHalfEdge),
    (traverseFrom R D e₀ fuel e path).outcome = .offDomain e' →
    e' ∈ (traverseFrom R D e₀ fuel e path).path ∧ e'.cell ∉ D := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path e' h
    rw [traverseFrom_zero] at h
    cases h
  | succ fuel ih =>
    intro e path e' h
    by_cases hD : e.cell ∈ D
    · cases hr : R.recoverRotor2 e.cell with
      | none =>
        rw [traverseFrom_missing R D e₀ fuel e path hD hr] at h
        cases h
      | some r =>
        by_cases hc : cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀
        · rw [traverseFrom_closed R D e₀ fuel e path hD r hr hc] at h
          cases h
        · rw [traverseFrom_cont R D e₀ fuel e path hD r hr hc] at h ⊢
          exact ih _ (e :: path) e' h
    · rw [traverseFrom_off R D e₀ fuel e path hD] at h ⊢
      cases h
      exact ⟨List.mem_cons_self .., hD⟩

/-- A missing-geometry failure records a presented state without a recoverable rotor. -/
theorem missing_spec : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge) (e' : LatticeHalfEdge),
    (traverseFrom R D e₀ fuel e path).outcome = .missingGeometry e' →
    e' ∈ (traverseFrom R D e₀ fuel e path).path ∧ e'.cell ∈ D ∧ R.recoverRotor2 e'.cell = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path e' h
    rw [traverseFrom_zero] at h
    cases h
  | succ fuel ih =>
    intro e path e' h
    by_cases hD : e.cell ∈ D
    · cases hr : R.recoverRotor2 e.cell with
      | none =>
        rw [traverseFrom_missing R D e₀ fuel e path hD hr] at h ⊢
        cases h
        exact ⟨List.mem_cons_self .., hD, hr⟩
      | some r =>
        by_cases hc : cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀
        · rw [traverseFrom_closed R D e₀ fuel e path hD r hr hc] at h
          cases h
        · rw [traverseFrom_cont R D e₀ fuel e path hD r hr hc] at h ⊢
          exact ih _ (e :: path) e' h
    · rw [traverseFrom_off R D e₀ fuel e path hD] at h
      cases h

/-! ### Stability and dependence on the presentation -/

/-- A closed traversal is unchanged by more fuel. -/
theorem traverseFrom_stable : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge),
    (traverseFrom R D e₀ fuel e path).outcome = .closed →
    ∀ fuel', fuel ≤ fuel' → traverseFrom R D e₀ fuel' e path = traverseFrom R D e₀ fuel e path := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path h
    rw [traverseFrom_zero] at h
    cases h
  | succ fuel ih =>
    intro e path h fuel' hf
    obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
    by_cases hD : e.cell ∈ D
    · cases hr : R.recoverRotor2 e.cell with
      | none =>
        rw [traverseFrom_missing R D e₀ fuel e path hD hr] at h
        cases h
      | some r =>
        by_cases hc : cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀
        · rw [traverseFrom_closed R D e₀ f' e path hD r hr hc, traverseFrom_closed R D e₀ fuel e path hD r hr hc]
        · rw [traverseFrom_cont R D e₀ fuel e path hD r hr hc] at h ⊢
          rw [traverseFrom_cont R D e₀ f' e path hD r hr hc]
          exact ih _ (e :: path) h f' (by omega)
    · rw [traverseFrom_off R D e₀ fuel e path hD] at h
      cases h

end Cases

/-- The traversal depends on the presentation through membership only. -/
theorem traverseFrom_mem_ext (R : StoredArcState) (D D' : List Cell) (hmem : ∀ x, x ∈ D ↔ x ∈ D')
    (e₀ : LatticeHalfEdge) : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List LatticeHalfEdge),
    traverseFrom R D e₀ fuel e path = traverseFrom R D' e₀ fuel e path := by
  intro fuel
  induction fuel with
  | zero => intro e path; rfl
  | succ fuel ih =>
    intro e path
    by_cases hD : e.cell ∈ D
    · have hD' : e.cell ∈ D' := (hmem _).mp hD
      cases hr : R.recoverRotor2 e.cell with
      | none => rw [traverseFrom_missing R D e₀ fuel e path hD hr, traverseFrom_missing R D' e₀ fuel e path hD' hr]
      | some r =>
        by_cases hc : cross ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).mate e.side⟩ = e₀
        · rw [traverseFrom_closed R D e₀ fuel e path hD r hr hc, traverseFrom_closed R D' e₀ fuel e path hD' r hr hc]
        · rw [traverseFrom_cont R D e₀ fuel e path hD r hr hc, traverseFrom_cont R D' e₀ fuel e path hD' r hr hc]
          exact ih _ (e :: path)
    · have hD' : e.cell ∉ D' := fun h => hD ((hmem _).mpr h)
      rw [traverseFrom_off R D e₀ fuel e path hD, traverseFrom_off R D' e₀ fuel e path hD']

/-- **Two closed reconstructions over presentations with equal membership are equal**, whatever the budgets
(each closed one is stable under the larger budget). -/
theorem reconstruct_eq_of_closed (R : StoredArcState) (D D' : List Cell) (hmem : ∀ x, x ∈ D ↔ x ∈ D')
    (h : (reconstructGamma R D).outcome = .closed) (h' : (reconstructGamma R D').outcome = .closed) :
    reconstructGamma R D = reconstructGamma R D' := by
  unfold reconstructGamma at h h' ⊢
  rcases Nat.le_total (budget D) (budget D') with hle | hle
  · rw [← traverseFrom_mem_ext R D D' hmem axisEdge (budget D') axisEdge [],
      traverseFrom_stable R D axisEdge (budget D) axisEdge [] h (budget D') hle]
  · rw [traverseFrom_mem_ext R D D' hmem axisEdge (budget D) axisEdge [],
      traverseFrom_stable R D' axisEdge (budget D') axisEdge [] h' (budget D) hle]

end TurmiteLean.Parity
