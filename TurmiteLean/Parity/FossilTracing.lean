import TurmiteLean.Parity.FossilLookup

/-!
# Bounded geometry-only tracing of one T_{i+3} fossil curve with recorded geometry

Node (9) of the frozen `M6_DEPENDENCY_GRAPH.md` traces the lap-(i+3) fossils — the T_{i+3} companions attached
at the canonical sites of the reviewed node-(8) pipeline — through the instrumented T_{i+3} lookup
`lookupTile3Q R D l o` of `FossilLookup.lean` (captured bundle, reconciled record, restricted T_i oracle).
The tracer is the reviewed node-(5) construction over the new lookup, reusing its types (`Visit`,
`CompOutcome`, `CompResult`, `statesPrefix`, `Terminal2`, `queriedCells`) unchanged:

* `traverse3From R D l o e₀ fuel e path` follows the looked-up tile mate and the crossing from the directed
  state `e` — the ONE lookup at each recorded state is shared between the arc construction (the recorded
  `Visit` keeps the state and the looked-up tile, whose stored arc is `Visit.arc`: no geometry is reread to
  manufacture the saved arc) and the advance — until the FIRST positive return to the initial directed state
  `e₀` (`.closed`; the closing arrival is not recorded a second time) or explicit exhaustion of the fuel
  (`.exhausted e`: the state at which the fuel ran out, neither recorded nor looked up). Closure compares
  directed states: a repeated cell, an anchor, or a visit to the cell of `e₀` through its other arc is a
  different directed state and continues.
* `traceFossil R D l o p₀ fuel` normalises a named start to its entry-side representative under the looked-up
  tile (`normalise3Q`); an entry start — every canonical site representative is one — is kept with no question
  asked (`normalise3Q_of_entry`, `traceFossil_of_entry`).

Proved, exactly as for the node-(5) tracer: the case equations (`traverse3From_zero`, `traverse3From_closed`,
`traverse3From_cont`); the exact path, transcript and terminal relation (`traverse3From_exact`); provenance
of every recorded visit and of its captured tile (`traverse3From_mem`, `traverse3From_tile`); entry orientation
(`traverse3From_entry`); fuel accounting (`traverse3From_length`, `traverse3From_exhausted_length`: an
exhausted trace recorded exactly `fuel` visits and is explicitly partial); stability of a closed outcome under
larger fuel (`traverse3From_stable`); lawful access (`transcriptPrefix3_rotorOutside`: every question is a rotor
question outside the original material); finite-footprint determinism (`traverse3From_det`,
`traceFossil_det`); and completeness in the lookup tiling (`traverse3From_complete`: fuel at least a minimal
positive period of `e₀` closes the trace with exactly that period recorded). Nothing here mentions σ₀, a
return, a history, an actual period or an actual tiling; the correspondence with the actual T_{i+3}
components is in `FossilCoverage.lean`.
-/

namespace TurmiteLean.Parity
open Classical

section Tracer
variable (R : StoredArcState) (D : List Cell) (l : List StoredArc) (o : {c : Cell // ¬ R.Material c} → Rotor)

/-- The visit of a directed state: the state with the lookup tiling's tile at its cell. -/
noncomputable def visitOf3 (e : LatticeHalfEdge) : Visit := ⟨e, lookupTiling3 R D l o e.cell⟩

theorem visitOf3_state (e : LatticeHalfEdge) : (visitOf3 R D l o e).state = e := rfl
theorem visitOf3_tile (e : LatticeHalfEdge) : (visitOf3 R D l o e).tile = lookupTiling3 R D l o e.cell := rfl

/-- The visits of Q⁰ e, …, Q^(m−1) e, oldest first. -/
noncomputable def visitPrefix3 (e : LatticeHalfEdge) (m : Nat) : List Visit :=
  (statesPrefix (lookupTiling3 R D l o) e m).map (visitOf3 R D l o)

/-- The questions of the lookups at Q⁰ e, …, Q^(m−1) e, in order. -/
noncomputable def transcriptPrefix3 (e : LatticeHalfEdge) (m : Nat) : List Query :=
  (statesPrefix (lookupTiling3 R D l o) e m).flatMap (fun s => (lookupTile3Q R D l o s.cell).2)

theorem visitPrefix3_zero (e : LatticeHalfEdge) : visitPrefix3 R D l o e 0 = [] := rfl

theorem visitPrefix3_succ (e : LatticeHalfEdge) (m : Nat) :
    visitPrefix3 R D l o e (m + 1) = visitOf3 R D l o e :: visitPrefix3 R D l o ((lookupTiling3 R D l o).curveGraph.Q e) m := rfl

theorem visitPrefix3_length (e : LatticeHalfEdge) (m : Nat) : (visitPrefix3 R D l o e m).length = m := by
  unfold visitPrefix3
  rw [List.length_map, statesPrefix_length]

theorem visitPrefix3_mem (e : LatticeHalfEdge) (m : Nat) (v : Visit) :
    v ∈ visitPrefix3 R D l o e m ↔ ∃ n, n < m ∧ v = visitOf3 R D l o ((lookupTiling3 R D l o).curveGraph.power n e) := by
  unfold visitPrefix3
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨n, hn, rfl⟩ := (statesPrefix_mem _ e m s).mp hs
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, (statesPrefix_mem _ e m _).mpr ⟨n, hn, rfl⟩, rfl⟩

theorem transcriptPrefix3_zero (e : LatticeHalfEdge) : transcriptPrefix3 R D l o e 0 = [] := rfl

theorem transcriptPrefix3_succ (e : LatticeHalfEdge) (m : Nat) :
    transcriptPrefix3 R D l o e (m + 1) =
      (lookupTile3Q R D l o e.cell).2 ++ transcriptPrefix3 R D l o ((lookupTiling3 R D l o).curveGraph.Q e) m := by
  unfold transcriptPrefix3
  rw [statesPrefix_succ, List.flatMap_cons]

/-- At most one query event per recorded visit. -/
theorem transcriptPrefix3_length_le (e : LatticeHalfEdge) : ∀ m : Nat, (transcriptPrefix3 R D l o e m).length ≤ m := by
  intro m
  induction m generalizing e with
  | zero => rw [transcriptPrefix3_zero]; exact Nat.le_refl 0
  | succ m ih =>
    rw [transcriptPrefix3_succ, List.length_append]
    have h1 := lookupTile3Q_length R D l o e.cell
    have h2 := ih ((lookupTiling3 R D l o).curveGraph.Q e)
    omega

theorem transcriptPrefix3_mem (e : LatticeHalfEdge) (m : Nat) (q : Query) :
    q ∈ transcriptPrefix3 R D l o e m ↔
      ∃ n, n < m ∧ q ∈ (lookupTile3Q R D l o ((lookupTiling3 R D l o).curveGraph.power n e).cell).2 := by
  unfold transcriptPrefix3
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, hq⟩
    obtain ⟨n, hn, rfl⟩ := (statesPrefix_mem _ e m s).mp hs
    exact ⟨n, hn, hq⟩
  · rintro ⟨n, hn, hq⟩
    exact ⟨_, (statesPrefix_mem _ e m _).mpr ⟨n, hn, rfl⟩, hq⟩

/-- **Lawful access**: every question of a transcript prefix is a rotor question outside the old material. -/
theorem transcriptPrefix3_rotorOutside (e : LatticeHalfEdge) (m : Nat) :
    ∀ q ∈ transcriptPrefix3 R D l o e m, q.RotorOutside R := by
  intro q hq
  obtain ⟨n, _, hq'⟩ := (transcriptPrefix3_mem R D l o e m q).mp hq
  exact lookupTile3Q_rotorOutside R D l o _ q hq'

theorem transcriptPrefix3_lawful (e : LatticeHalfEdge) (m : Nat) : ∀ q ∈ transcriptPrefix3 R D l o e m, q.Lawful R :=
  fun q hq => Query.lawful_of_rotorOutside R q (transcriptPrefix3_rotorOutside R D l o e m q hq)

/-! ## The traversal -/

/-- The bounded traversal from the directed state `e` with the initial state `e₀`: at each state one lookup
(recorded with the state), the advance through the looked-up tile mate and the crossing, the closure test
against `e₀`; exhaustion at zero fuel without a lookup. -/
noncomputable def traverse3From (e₀ : LatticeHalfEdge) : Nat → LatticeHalfEdge → List Visit → CompResult
  | 0, e, path => ⟨.exhausted e, path, []⟩
  | fuel + 1, e, path =>
    if cross ⟨e.cell, (lookupTile3Q R D l o e.cell).1.mate e.side⟩ = e₀ then
      ⟨.closed, ⟨e, (lookupTile3Q R D l o e.cell).1⟩ :: path, (lookupTile3Q R D l o e.cell).2⟩
    else
      ⟨(traverse3From e₀ fuel (cross ⟨e.cell, (lookupTile3Q R D l o e.cell).1.mate e.side⟩)
          (⟨e, (lookupTile3Q R D l o e.cell).1⟩ :: path)).outcome,
        (traverse3From e₀ fuel (cross ⟨e.cell, (lookupTile3Q R D l o e.cell).1.mate e.side⟩)
          (⟨e, (lookupTile3Q R D l o e.cell).1⟩ :: path)).path,
        (lookupTile3Q R D l o e.cell).2 ++
          (traverse3From e₀ fuel (cross ⟨e.cell, (lookupTile3Q R D l o e.cell).1.mate e.side⟩)
            (⟨e, (lookupTile3Q R D l o e.cell).1⟩ :: path)).transcript⟩

/-- Entry-side normalisation of a named start under the looked-up T_{i+3} tile, with its questions: an entry
half-edge is kept and nothing is asked; an exit half-edge is replaced by its in-cell mate (the same tile
arc), one lookup. -/
noncomputable def normalise3Q (p : LatticeHalfEdge) : LatticeHalfEdge × List Query :=
  if TruchetOrientation.isEntry p = true then (p, [])
  else (⟨p.cell, (lookupTile3Q R D l o p.cell).1.mate p.side⟩, (lookupTile3Q R D l o p.cell).2)

/-- The public companion tracer: normalise the start, trace, prepend the normalisation's questions. -/
noncomputable def traceFossil (p₀ : LatticeHalfEdge) (fuel : Nat) : CompResult :=
  ⟨(traverse3From R D l o (normalise3Q R D l o p₀).1 fuel (normalise3Q R D l o p₀).1 []).outcome,
    (traverse3From R D l o (normalise3Q R D l o p₀).1 fuel (normalise3Q R D l o p₀).1 []).path,
    (normalise3Q R D l o p₀).2 ++ (traverse3From R D l o (normalise3Q R D l o p₀).1 fuel (normalise3Q R D l o p₀).1 []).transcript⟩

/-! ### Normalisation -/

theorem normalise3Q_of_entry (p : LatticeHalfEdge) (h : TruchetOrientation.isEntry p = true) :
    normalise3Q R D l o p = (p, []) := by
  simp only [normalise3Q, h, ↓reduceIte]

theorem normalise3Q_of_exit (p : LatticeHalfEdge) (h : ¬ TruchetOrientation.isEntry p = true) :
    normalise3Q R D l o p = (⟨p.cell, (lookupTile3Q R D l o p.cell).1.mate p.side⟩, (lookupTile3Q R D l o p.cell).2) := by
  simp only [normalise3Q, h, Bool.false_eq_true, ↓reduceIte]

theorem normalise3Q_entry (p : LatticeHalfEdge) : TruchetOrientation.isEntry (normalise3Q R D l o p).1 = true := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise3Q_of_entry R D l o p h]
    exact h
  · rw [normalise3Q_of_exit R D l o p h]
    show TruchetOrientation.isEntry ⟨p.cell, (lookupTile3Q R D l o p.cell).1.mate p.side⟩ = true
    rw [lookupTile3Q_fst]
    show TruchetOrientation.isEntry ((lookupTiling3 R D l o).internal p) = true
    rw [TruchetOrientation.internal_entry]
    cases hh : TruchetOrientation.isEntry p
    · rfl
    · exact absurd hh h

theorem normalise3Q_cell (p : LatticeHalfEdge) : (normalise3Q R D l o p).1.cell = p.cell := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise3Q_of_entry R D l o p h]
  · rw [normalise3Q_of_exit R D l o p h]

/-- Normalisation keeps the curve of the lookup tiling (the same tile arc). -/
theorem normalise3Q_connected (p : LatticeHalfEdge) :
    (lookupTiling3 R D l o).CurveConnected p (normalise3Q R D l o p).1 := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise3Q_of_entry R D l o p h]
    exact .refl _
  · rw [normalise3Q_of_exit R D l o p h]
    show (lookupTiling3 R D l o).CurveConnected p ⟨p.cell, (lookupTile3Q R D l o p.cell).1.mate p.side⟩
    rw [lookupTile3Q_fst]
    exact (AlternatingGraph.Connected.refl (G := (lookupTiling3 R D l o).curveGraph) p).repairing

theorem normalise3Q_rotorOutside (p : LatticeHalfEdge) : ∀ q ∈ (normalise3Q R D l o p).2, q.RotorOutside R := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise3Q_of_entry R D l o p h]
    intro q hq
    cases hq
  · rw [normalise3Q_of_exit R D l o p h]
    exact lookupTile3Q_rotorOutside R D l o p.cell

theorem normalise3Q_length (p : LatticeHalfEdge) : (normalise3Q R D l o p).2.length ≤ 1 := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise3Q_of_entry R D l o p h]
    show ([] : List Query).length ≤ 1
    decide
  · rw [normalise3Q_of_exit R D l o p h]
    exact lookupTile3Q_length R D l o p.cell

theorem normalise3Q_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (p : LatticeHalfEdge)
    (h : ∀ q ∈ (normalise3Q R D l o p).2, q.AgreesRotor R o') : normalise3Q R D l o' p = normalise3Q R D l o p := by
  by_cases hp : TruchetOrientation.isEntry p = true
  · rw [normalise3Q_of_entry R D l o p hp, normalise3Q_of_entry R D l o' p hp]
  · rw [normalise3Q_of_exit R D l o p hp] at h ⊢
    rw [normalise3Q_of_exit R D l o' p hp, lookupTile3Q_det R D l o o' p.cell h]

/-- The public tracer from an entry start is the generic traversal from it, with no normalisation question. -/
theorem traceFossil_of_entry (p₀ : LatticeHalfEdge) (h : TruchetOrientation.isEntry p₀ = true) (fuel : Nat) :
    traceFossil R D l o p₀ fuel = traverse3From R D l o p₀ fuel p₀ [] := by
  unfold traceFossil
  rw [normalise3Q_of_entry R D l o p₀ h]
  rfl

/-! ### Case equations -/

theorem traverse3From_zero (e₀ e : LatticeHalfEdge) (path : List Visit) :
    traverse3From R D l o e₀ 0 e path = ⟨.exhausted e, path, []⟩ := rfl

theorem traverse3From_closed (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit)
    (hc : (lookupTiling3 R D l o).curveGraph.Q e = e₀) :
    traverse3From R D l o e₀ (fuel + 1) e path = ⟨.closed, visitOf3 R D l o e :: path, (lookupTile3Q R D l o e.cell).2⟩ := by
  have hc' : (cross ⟨e.cell, (lookupTile3Q R D l o e.cell).1.mate e.side⟩ = e₀) = True :=
    eq_true (by rw [lookupTile3Q_step]; exact hc)
  simp only [traverse3From, hc', ↓reduceIte]
  show (⟨.closed, ⟨e, (lookupTile3Q R D l o e.cell).1⟩ :: path, _⟩ : CompResult) = ⟨.closed, ⟨e, lookupTiling3 R D l o e.cell⟩ :: path, _⟩
  rw [lookupTile3Q_fst]

theorem traverse3From_cont (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit)
    (hc : (lookupTiling3 R D l o).curveGraph.Q e ≠ e₀) :
    traverse3From R D l o e₀ (fuel + 1) e path =
      ⟨(traverse3From R D l o e₀ fuel ((lookupTiling3 R D l o).curveGraph.Q e) (visitOf3 R D l o e :: path)).outcome,
        (traverse3From R D l o e₀ fuel ((lookupTiling3 R D l o).curveGraph.Q e) (visitOf3 R D l o e :: path)).path,
        (lookupTile3Q R D l o e.cell).2 ++
          (traverse3From R D l o e₀ fuel ((lookupTiling3 R D l o).curveGraph.Q e) (visitOf3 R D l o e :: path)).transcript⟩ := by
  have hc' : (cross ⟨e.cell, (lookupTile3Q R D l o e.cell).1.mate e.side⟩ = e₀) = False :=
    eq_false (by rw [lookupTile3Q_step]; exact hc)
  simp only [traverse3From, hc', ↓reduceIte]
  have hv : (⟨e, (lookupTile3Q R D l o e.cell).1⟩ : Visit) = visitOf3 R D l o e := by
    unfold visitOf3
    rw [lookupTile3Q_fst]
  rw [lookupTile3Q_step, hv]

/-! ### The exact path, transcript and terminal relation -/

theorem traverse3From_exact (e₀ : LatticeHalfEdge) : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit),
    ∃ m, (traverse3From R D l o e₀ fuel e path).path = (visitPrefix3 R D l o e m).reverse ++ path ∧
      (traverse3From R D l o e₀ fuel e path).transcript = transcriptPrefix3 R D l o e m ∧
      Terminal2 (lookupTiling3 R D l o) e₀ e fuel (traverse3From R D l o e₀ fuel e path).outcome m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [traverse3From_zero]
      rfl
    · rw [traverse3From_zero]
      rfl
    · rw [traverse3From_zero]
      show 0 = 0 ∧ e = (lookupTiling3 R D l o).curveGraph.power 0 e ∧
        ∀ k, 0 < k → k ≤ 0 → (lookupTiling3 R D l o).curveGraph.power k e ≠ e₀
      exact ⟨rfl, rfl, fun k hk hk0 => absurd hk0 (by omega)⟩
  | succ fuel ih =>
    intro e path
    by_cases hc : (lookupTiling3 R D l o).curveGraph.Q e = e₀
    · refine ⟨1, ?_, ?_, ?_⟩
      · rw [traverse3From_closed R D l o e₀ fuel e path hc]
        rfl
      · rw [traverse3From_closed R D l o e₀ fuel e path hc]
        show (lookupTile3Q R D l o e.cell).2 = (lookupTile3Q R D l o e.cell).2 ++ []
        rw [List.append_nil]
      · rw [traverse3From_closed R D l o e₀ fuel e path hc]
        show 0 < 1 ∧ 1 ≤ fuel + 1 ∧ (lookupTiling3 R D l o).curveGraph.power 1 e = e₀ ∧
          ∀ k, 0 < k → k < 1 → (lookupTiling3 R D l o).curveGraph.power k e ≠ e₀
        exact ⟨by omega, by omega, hc, fun k hk hk1 => absurd hk1 (by omega)⟩
    · rw [traverse3From_cont R D l o e₀ fuel e path hc]
      obtain ⟨m, hpath, htr, hterm⟩ := ih ((lookupTiling3 R D l o).curveGraph.Q e) (visitOf3 R D l o e :: path)
      refine ⟨m + 1, ?_, ?_, ?_⟩
      · show (traverse3From R D l o e₀ fuel _ _).path = _
        rw [hpath, visitPrefix3_succ, List.reverse_cons, List.append_assoc]
        rfl
      · show (lookupTile3Q R D l o e.cell).2 ++ (traverse3From R D l o e₀ fuel _ _).transcript = _
        rw [htr, transcriptPrefix3_succ]
      · show Terminal2 (lookupTiling3 R D l o) e₀ e (fuel + 1) (traverse3From R D l o e₀ fuel _ _).outcome (m + 1)
        cases hout : (traverse3From R D l o e₀ fuel ((lookupTiling3 R D l o).curveGraph.Q e) (visitOf3 R D l o e :: path)).outcome with
        | closed =>
          rw [hout] at hterm
          obtain ⟨hm0, hmf, hper, hmin⟩ := hterm
          show 0 < m + 1 ∧ m + 1 ≤ fuel + 1 ∧ (lookupTiling3 R D l o).curveGraph.power (m + 1) e = e₀ ∧
            ∀ k, 0 < k → k < m + 1 → (lookupTiling3 R D l o).curveGraph.power k e ≠ e₀
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [(lookupTiling3 R D l o).curveGraph.power_succ_right]
            exact hper
          · intro k hk hkm
            cases k with
            | zero => exact absurd hk (by omega)
            | succ j =>
              rw [(lookupTiling3 R D l o).curveGraph.power_succ_right]
              cases j with
              | zero => exact hc
              | succ j => exact hmin (j + 1) (by omega) (by omega)
        | exhausted e' =>
          rw [hout] at hterm
          obtain ⟨hmf, he', hno⟩ := hterm
          show m + 1 = fuel + 1 ∧ e' = (lookupTiling3 R D l o).curveGraph.power (fuel + 1) e ∧
            ∀ k, 0 < k → k ≤ fuel + 1 → (lookupTiling3 R D l o).curveGraph.power k e ≠ e₀
          refine ⟨by omega, ?_, ?_⟩
          · rw [he', (lookupTiling3 R D l o).curveGraph.power_succ_right]
          · intro k hk hkf
            cases k with
            | zero => exact absurd hk (by omega)
            | succ j =>
              rw [(lookupTiling3 R D l o).curveGraph.power_succ_right]
              cases j with
              | zero => exact hc
              | succ j => exact hno (j + 1) (by omega) (by omega)

/-- A closed traversal returned to `e₀` for the first time after m advances within the fuel, recording
exactly the visits of the m states before the return. -/
theorem traverse3From_closed_spec (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit)
    (h : (traverse3From R D l o e₀ fuel e path).outcome = .closed) :
    ∃ m, 0 < m ∧ m ≤ fuel ∧ (lookupTiling3 R D l o).curveGraph.power m e = e₀ ∧
      (∀ k, 0 < k → k < m → (lookupTiling3 R D l o).curveGraph.power k e ≠ e₀) ∧
      (traverse3From R D l o e₀ fuel e path).path = (visitPrefix3 R D l o e m).reverse ++ path ∧
      (traverse3From R D l o e₀ fuel e path).transcript = transcriptPrefix3 R D l o e m := by
  obtain ⟨m, hpath, htr, hterm⟩ := traverse3From_exact R D l o e₀ fuel e path
  rw [h] at hterm
  obtain ⟨hm0, hmf, hper, hmin⟩ := hterm
  exact ⟨m, hm0, hmf, hper, hmin, hpath, htr⟩

/-- **An exhausted traversal is explicitly partial**: it recorded exactly `fuel` visits, stopped at Q^fuel e,
and made no positive return within the fuel. -/
theorem traverse3From_exhausted_spec (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit)
    (e' : LatticeHalfEdge) (h : (traverse3From R D l o e₀ fuel e path).outcome = .exhausted e') :
    e' = (lookupTiling3 R D l o).curveGraph.power fuel e ∧
      (traverse3From R D l o e₀ fuel e path).path = (visitPrefix3 R D l o e fuel).reverse ++ path ∧
      (traverse3From R D l o e₀ fuel e path).transcript = transcriptPrefix3 R D l o e fuel ∧
      ∀ k, 0 < k → k ≤ fuel → (lookupTiling3 R D l o).curveGraph.power k e ≠ e₀ := by
  obtain ⟨m, hpath, htr, hterm⟩ := traverse3From_exact R D l o e₀ fuel e path
  rw [h] at hterm
  obtain ⟨hmf, he', hno⟩ := hterm
  subst hmf
  exact ⟨he', hpath, htr, hno⟩

theorem traverse3From_exhausted_length (e₀ : LatticeHalfEdge) (fuel : Nat) (e e' : LatticeHalfEdge)
    (h : (traverse3From R D l o e₀ fuel e []).outcome = .exhausted e') :
    (traverse3From R D l o e₀ fuel e []).path.length = fuel := by
  obtain ⟨_, hpath, _, _⟩ := traverse3From_exhausted_spec R D l o e₀ fuel e [] e' h
  rw [hpath, List.append_nil, List.length_reverse, visitPrefix3_length]

/-! ### Step invariants -/

/-- **Provenance**: every recorded visit is in the incoming path or is the visit of a directed state Q^n e
reached within the fuel. -/
theorem traverse3From_mem (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (v : Visit)
    (hv : v ∈ (traverse3From R D l o e₀ fuel e path).path) :
    v ∈ path ∨ ∃ n, n ≤ fuel ∧ v = visitOf3 R D l o ((lookupTiling3 R D l o).curveGraph.power n e) := by
  obtain ⟨m, hpath, _, hterm⟩ := traverse3From_exact R D l o e₀ fuel e path
  have hmf : m ≤ fuel := by
    cases hout : (traverse3From R D l o e₀ fuel e path).outcome with
    | closed => rw [hout] at hterm; exact hterm.2.1
    | exhausted e' =>
      rw [hout] at hterm
      obtain ⟨hmf, _, _⟩ := hterm
      omega
  rw [hpath, List.mem_append, List.mem_reverse] at hv
  rcases hv with hv | hv
  · obtain ⟨n, hn, rfl⟩ := (visitPrefix3_mem R D l o e m v).mp hv
    exact Or.inr ⟨n, by omega, rfl⟩
  · exact Or.inl hv

/-- **Recorded-geometry provenance**: the tile of every recorded visit is the lookup tiling's tile at its
cell — the stored arc `Visit.arc` is built from the recorded geometry, no reread. -/
theorem traverse3From_tile (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (v : Visit)
    (hv : v ∈ (traverse3From R D l o e₀ fuel e path).path) : v ∈ path ∨ v.tile = lookupTiling3 R D l o v.state.cell := by
  rcases traverse3From_mem R D l o e₀ fuel e path v hv with h | ⟨n, _, rfl⟩
  · exact Or.inl h
  · exact Or.inr rfl

/-- **Entry status**: every recorded state has the entry status of the start. -/
theorem traverse3From_entry (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (v : Visit)
    (hv : v ∈ (traverse3From R D l o e₀ fuel e path).path) :
    v ∈ path ∨ TruchetOrientation.isEntry v.state = TruchetOrientation.isEntry e := by
  rcases traverse3From_mem R D l o e₀ fuel e path v hv with h | ⟨n, _, rfl⟩
  · exact Or.inl h
  · right
    show TruchetOrientation.isEntry ((lookupTiling3 R D l o).curveGraph.power n e) = _
    rw [TruchetOrientation.power_entry]

/-- **Fuel accounting**: at most `fuel` visits are recorded, and the transcript has at most one event per
recorded visit. -/
theorem traverse3From_length (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) :
    ∃ m, m ≤ fuel ∧ (traverse3From R D l o e₀ fuel e path).path.length = m + path.length ∧
      (traverse3From R D l o e₀ fuel e path).transcript.length ≤ m := by
  obtain ⟨m, hpath, htr, hterm⟩ := traverse3From_exact R D l o e₀ fuel e path
  have hmf : m ≤ fuel := by
    cases hout : (traverse3From R D l o e₀ fuel e path).outcome with
    | closed => rw [hout] at hterm; exact hterm.2.1
    | exhausted e' =>
      rw [hout] at hterm
      obtain ⟨hmf, _, _⟩ := hterm
      omega
  refine ⟨m, hmf, ?_, ?_⟩
  · rw [hpath, List.length_append, List.length_reverse, visitPrefix3_length]
  · rw [htr]
    exact transcriptPrefix3_length_le R D l o e m

theorem traverse3From_rotorOutside (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) :
    ∀ q ∈ (traverse3From R D l o e₀ fuel e path).transcript, q.RotorOutside R := by
  obtain ⟨m, _, htr, _⟩ := traverse3From_exact R D l o e₀ fuel e path
  rw [htr]
  exact transcriptPrefix3_rotorOutside R D l o e m

/-- **Stability**: a closed traversal is reproduced verbatim at any larger fuel. -/
theorem traverse3From_stable (e₀ : LatticeHalfEdge) (fuel fuel' : Nat) (hle : fuel ≤ fuel') (e : LatticeHalfEdge)
    (path : List Visit) (h : (traverse3From R D l o e₀ fuel e path).outcome = .closed) :
    traverse3From R D l o e₀ fuel' e path = traverse3From R D l o e₀ fuel e path := by
  obtain ⟨m, hm0, hmf, hper, hmin, hpath, htr⟩ := traverse3From_closed_spec R D l o e₀ fuel e path h
  obtain ⟨m', hpath', htr', hterm'⟩ := traverse3From_exact R D l o e₀ fuel' e path
  cases hout : (traverse3From R D l o e₀ fuel' e path).outcome with
  | exhausted e' =>
    rw [hout] at hterm'
    exact absurd hper (hterm'.2.2 m hm0 (by omega))
  | closed =>
    rw [hout] at hterm'
    obtain ⟨hm0', _, hper', hmin'⟩ := hterm'
    have hmm : m = m' := by
      rcases Nat.lt_trichotomy m m' with hlt | heq | hgt
      · exact absurd hper (hmin' m hm0 hlt)
      · exact heq
      · exact absurd hper' (hmin m' hm0' hgt)
    subst hmm
    apply CompResult.ext'
    · rw [hout, h]
    · rw [hpath', hpath]
    · rw [htr', htr]

/-! ### Finite-footprint determinism -/

theorem traverse3From_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (e₀ : LatticeHalfEdge) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit),
    (∀ q ∈ (traverse3From R D l o e₀ fuel e path).transcript, q.AgreesRotor R o') →
    traverse3From R D l o' e₀ fuel e path = traverse3From R D l o e₀ fuel e path := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path _
    rw [traverse3From_zero, traverse3From_zero]
  | succ fuel ih =>
    intro e path h
    by_cases hc : (lookupTiling3 R D l o).curveGraph.Q e = e₀
    · rw [traverse3From_closed R D l o e₀ fuel e path hc] at h
      have hl := lookupTile3Q_det R D l o o' e.cell h
      have hc' : (lookupTiling3 R D l o').curveGraph.Q e = e₀ := by
        rw [← lookupTile3Q_step, hl, lookupTile3Q_step]
        exact hc
      rw [traverse3From_closed R D l o' e₀ fuel e path hc', traverse3From_closed R D l o e₀ fuel e path hc]
      show (⟨.closed, ⟨e, lookupTiling3 R D l o' e.cell⟩ :: path, (lookupTile3Q R D l o' e.cell).2⟩ : CompResult) =
        ⟨.closed, ⟨e, lookupTiling3 R D l o e.cell⟩ :: path, (lookupTile3Q R D l o e.cell).2⟩
      rw [← lookupTile3Q_fst, ← lookupTile3Q_fst, hl]
    · rw [traverse3From_cont R D l o e₀ fuel e path hc] at h
      have hq : ∀ q ∈ (lookupTile3Q R D l o e.cell).2, q.AgreesRotor R o' :=
        fun q hq => h q (List.mem_append.mpr (Or.inl hq))
      have hrest : ∀ q ∈ (traverse3From R D l o e₀ fuel ((lookupTiling3 R D l o).curveGraph.Q e) (visitOf3 R D l o e :: path)).transcript,
          q.AgreesRotor R o' :=
        fun q hq => h q (List.mem_append.mpr (Or.inr hq))
      have hl := lookupTile3Q_det R D l o o' e.cell hq
      have hQ : (lookupTiling3 R D l o').curveGraph.Q e = (lookupTiling3 R D l o).curveGraph.Q e := by
        rw [← lookupTile3Q_step, ← lookupTile3Q_step, hl]
      have hc' : (lookupTiling3 R D l o').curveGraph.Q e ≠ e₀ := by
        rw [hQ]
        exact hc
      have hv : visitOf3 R D l o' e = visitOf3 R D l o e := by
        show (⟨e, lookupTiling3 R D l o' e.cell⟩ : Visit) = ⟨e, lookupTiling3 R D l o e.cell⟩
        rw [← lookupTile3Q_fst, ← lookupTile3Q_fst, hl]
      rw [traverse3From_cont R D l o' e₀ fuel e path hc', traverse3From_cont R D l o e₀ fuel e path hc, hQ, hv, hl,
        ih _ _ hrest]

/-- **Finite-footprint determinism of the public tracer**: an oracle that returns the recorded answers on
the recorded questions of one execution gives the same outcome, path (with tiles) and transcript. -/
theorem traceFossil_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (p₀ : LatticeHalfEdge) (fuel : Nat)
    (h : ∀ q ∈ (traceFossil R D l o p₀ fuel).transcript, q.AgreesRotor R o') :
    traceFossil R D l o' p₀ fuel = traceFossil R D l o p₀ fuel := by
  have hn : ∀ q ∈ (normalise3Q R D l o p₀).2, q.AgreesRotor R o' :=
    fun q hq => h q (List.mem_append.mpr (Or.inl hq))
  have hrest : ∀ q ∈ (traverse3From R D l o (normalise3Q R D l o p₀).1 fuel (normalise3Q R D l o p₀).1 []).transcript,
      q.AgreesRotor R o' :=
    fun q hq => h q (List.mem_append.mpr (Or.inr hq))
  have hN := normalise3Q_det R D l o o' p₀ hn
  unfold traceFossil
  rw [hN, traverse3From_det R D l o o' _ fuel _ [] hrest]

/-! ### Completeness in the lookup tiling -/

/-- With fuel at least a minimal positive period of `e₀` in the lookup tiling, the traversal from `e₀` is
closed and records exactly that period. -/
theorem traverse3From_complete (e₀ : LatticeHalfEdge) (L : CurvePeriod (lookupTiling3 R D l o) e₀) (fuel : Nat)
    (hf : L.length ≤ fuel) :
    traverse3From R D l o e₀ fuel e₀ [] =
      ⟨.closed, (visitPrefix3 R D l o e₀ L.length).reverse, transcriptPrefix3 R D l o e₀ L.length⟩ := by
  obtain ⟨m, hpath, htr, hterm⟩ := traverse3From_exact R D l o e₀ fuel e₀ []
  cases hout : (traverse3From R D l o e₀ fuel e₀ []).outcome with
  | exhausted e' =>
    rw [hout] at hterm
    exact absurd L.period (hterm.2.2 L.length L.positive hf)
  | closed =>
    rw [hout] at hterm
    obtain ⟨hm0, _, hper, hmin⟩ := hterm
    have hmL : m = L.length := by
      rcases Nat.lt_trichotomy m L.length with hlt | heq | hgt
      · exact absurd hper (L.not_base_of_lt m hm0 hlt)
      · exact heq
      · exact absurd L.period (hmin L.length L.positive hgt)
    subst hmL
    apply CompResult.ext'
    · exact hout
    · rw [hpath, List.append_nil]
    · exact htr

end Tracer

end TurmiteLean.Parity
