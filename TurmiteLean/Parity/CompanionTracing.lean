import TurmiteLean.Parity.CompanionLookup

/-!
# Bounded geometry-only tracing of one T_{i+2} curve with recorded geometry

Node (5) traces the T_{i+2} companion through a site's other arc. `traverse2From R o e₀ fuel e path` follows
the T_{i+2} tile mate and the crossing from the directed state `e`, through the instrumented lookup
`lookupTile2Q` — the ONE lookup at each recorded state is shared between the arc construction (the recorded
`Visit` keeps the state and the looked-up tile, whose stored arc is `Visit.arc`) and the advance (the mate
of the state's side under that tile, then `cross`) — until a positive return to the initial directed state
`e₀` (`.closed`) or explicit exhaustion of the fuel (`.exhausted e`, the state at which the fuel ran out,
not recorded, with no lookup there). Closure compares directed states: a later visit to the cell of `e₀`
through its other arc is a different directed state and continues; no parity anchor, no incidental repeated
cell and no shortcut of any kind stops the trace. The public tracer `traceCompanion R o p₀ fuel` normalises
a named start to its entry-side representative under the looked-up tile (`normalise2Q`; a start that is
already an entry half-edge — every reconstructed site representative is one — is kept with no question
asked, `normalise2Q_of_entry`).

Proved, for the generic traversal: the case equations (`traverse2From_zero`, `traverse2From_closed`,
`traverse2From_cont`); **the exact path, transcript and terminal relation** (`traverse2From_exact`: the
recorded path is the reverse of the visited prefix `visitPrefix` — the visits of Q⁰ e, …, Q^(m−1) e of the
lookup tiling — appended to the incoming path, the transcript is the ordered concatenation of those states'
lookup questions, `transcriptPrefix`, and `Terminal2` ties m to the outcome: closed ⇔ m is the FIRST positive
return to `e₀` within the fuel, exhausted ⇔ m = fuel with no return within the fuel); the step invariants
(`traverse2From_mem`: every recorded visit is the visit of a directed state Q^n e; `traverse2From_tile`:
its tile is the lookup tiling's tile at its cell — recorded-geometry provenance, so `Visit.arc` needs no
reread; `traverse2From_entry`: entry status); fuel accounting (`traverse2From_length`: m ≤ fuel recorded
visits; `traverse2From_exhausted_length`: an exhausted trace recorded exactly `fuel` visits and is explicitly
partial); stability of a closed outcome under larger fuel (`traverse2From_stable`); query bounds
(`transcriptPrefix_length_le`: at most one event per recorded visit; `queriedCells_dedup_le`: distinct
queried cells are at most the events — events and distinct cells are different counts); lawful access
(`transcriptPrefix_rotorOutside`: every question is a rotor question outside the old material); and
**finite-footprint determinism** (`traverse2From_det`, `traceCompanion_det`: an oracle returning the recorded
answers on the recorded questions gives the same outcome, path with tiles and transcript). Completeness
in the lookup tiling (`traverse2From_complete`): with fuel at least a minimal positive period of `e₀` the
trace is closed and records exactly that period. Nothing here mentions σ₀, a return, a history or an
actual tiling; the correspondence with the actual T_{i+2} components is in `CompanionCoverage.lean`.
-/

namespace TurmiteLean.Parity
open Classical

/-- A recorded directed state with the tile looked up at its cell. -/
structure Visit where
  state : LatticeHalfEdge
  tile : Tile

/-- The stored arc of a recorded visit: the arc of the recorded tile through the state's side. -/
def Visit.arc (v : Visit) : StoredArc := ⟨v.state.cell, v.tile.corner v.state.side⟩

/-- The outcomes of a companion trace. -/
inductive CompOutcome where
  /-- A positive return to the initial directed state. -/
  | closed
  /-- The fuel ran out at the directed state `e` (not recorded). -/
  | exhausted (e : LatticeHalfEdge)

def CompOutcome.isClosed : CompOutcome → Bool
  | .closed => true
  | .exhausted _ => false

theorem CompOutcome.isClosed_iff (out : CompOutcome) : out.isClosed = true ↔ out = .closed := by
  cases out <;> simp [CompOutcome.isClosed]

/-- The result of a companion trace: the outcome, the recorded visits (newest first) and the transcript (in
the order the questions were asked). -/
structure CompResult where
  outcome : CompOutcome
  path : List Visit
  transcript : List Query

theorem CompResult.ext' {r r' : CompResult} (h1 : r.outcome = r'.outcome) (h2 : r.path = r'.path)
    (h3 : r.transcript = r'.transcript) : r = r' := by
  cases r
  cases r'
  cases h1
  cases h2
  cases h3
  rfl

/-- The directed states e, Q e, …, Q^(m−1) e of a tiling, oldest first. -/
def statesPrefix (T : Configuration) : LatticeHalfEdge → Nat → List LatticeHalfEdge
  | _, 0 => []
  | e, m + 1 => e :: statesPrefix T (T.curveGraph.Q e) m

theorem statesPrefix_zero (T : Configuration) (e : LatticeHalfEdge) : statesPrefix T e 0 = [] := rfl

theorem statesPrefix_succ (T : Configuration) (e : LatticeHalfEdge) (m : Nat) :
    statesPrefix T e (m + 1) = e :: statesPrefix T (T.curveGraph.Q e) m := rfl

theorem statesPrefix_length (T : Configuration) : ∀ (e : LatticeHalfEdge) (m : Nat),
    (statesPrefix T e m).length = m
  | _, 0 => rfl
  | e, m + 1 => by
    rw [statesPrefix_succ, List.length_cons, statesPrefix_length T _ m]

theorem statesPrefix_eq_map (T : Configuration) : ∀ (e : LatticeHalfEdge) (m : Nat),
    statesPrefix T e m = (List.range m).map (fun n => T.curveGraph.power n e)
  | _, 0 => rfl
  | e, m + 1 => by
    rw [statesPrefix_succ, statesPrefix_eq_map T _ m, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro n _
    show T.curveGraph.power n (T.curveGraph.Q e) = T.curveGraph.power (n + 1) e
    rw [T.curveGraph.power_succ_right]

theorem statesPrefix_mem (T : Configuration) (e : LatticeHalfEdge) (m : Nat) (k : LatticeHalfEdge) :
    k ∈ statesPrefix T e m ↔ ∃ n, n < m ∧ T.curveGraph.power n e = k := by
  rw [statesPrefix_eq_map, List.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, List.mem_range.mp hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, List.mem_range.mpr hn, rfl⟩

section Tracer
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)

/-- The visit of a directed state: the state with the lookup tiling's tile at its cell. -/
noncomputable def visitOf (e : LatticeHalfEdge) : Visit := ⟨e, lookupTiling2 R o e.cell⟩

theorem visitOf_state (e : LatticeHalfEdge) : (visitOf R o e).state = e := rfl
theorem visitOf_tile (e : LatticeHalfEdge) : (visitOf R o e).tile = lookupTiling2 R o e.cell := rfl

/-- The visits of Q⁰ e, …, Q^(m−1) e, oldest first. -/
noncomputable def visitPrefix (e : LatticeHalfEdge) (m : Nat) : List Visit :=
  (statesPrefix (lookupTiling2 R o) e m).map (visitOf R o)

/-- The questions of the lookups at Q⁰ e, …, Q^(m−1) e, in order. -/
noncomputable def transcriptPrefix (e : LatticeHalfEdge) (m : Nat) : List Query :=
  (statesPrefix (lookupTiling2 R o) e m).flatMap (fun s => (lookupTile2Q R o s.cell).2)

theorem visitPrefix_zero (e : LatticeHalfEdge) : visitPrefix R o e 0 = [] := rfl

theorem visitPrefix_succ (e : LatticeHalfEdge) (m : Nat) :
    visitPrefix R o e (m + 1) = visitOf R o e :: visitPrefix R o ((lookupTiling2 R o).curveGraph.Q e) m := rfl

theorem visitPrefix_length (e : LatticeHalfEdge) (m : Nat) : (visitPrefix R o e m).length = m := by
  unfold visitPrefix
  rw [List.length_map, statesPrefix_length]

theorem visitPrefix_mem (e : LatticeHalfEdge) (m : Nat) (v : Visit) :
    v ∈ visitPrefix R o e m ↔ ∃ n, n < m ∧ v = visitOf R o ((lookupTiling2 R o).curveGraph.power n e) := by
  unfold visitPrefix
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨n, hn, rfl⟩ := (statesPrefix_mem _ e m s).mp hs
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, (statesPrefix_mem _ e m _).mpr ⟨n, hn, rfl⟩, rfl⟩

theorem transcriptPrefix_zero (e : LatticeHalfEdge) : transcriptPrefix R o e 0 = [] := rfl

theorem transcriptPrefix_succ (e : LatticeHalfEdge) (m : Nat) :
    transcriptPrefix R o e (m + 1) =
      (lookupTile2Q R o e.cell).2 ++ transcriptPrefix R o ((lookupTiling2 R o).curveGraph.Q e) m := by
  unfold transcriptPrefix
  rw [statesPrefix_succ, List.flatMap_cons]

/-- At most one query event per recorded visit. -/
theorem transcriptPrefix_length_le (e : LatticeHalfEdge) : ∀ m : Nat, (transcriptPrefix R o e m).length ≤ m := by
  intro m
  induction m generalizing e with
  | zero => rw [transcriptPrefix_zero]; exact Nat.le_refl 0
  | succ m ih =>
    rw [transcriptPrefix_succ, List.length_append]
    have h1 := lookupTile2Q_length R o e.cell
    have h2 := ih ((lookupTiling2 R o).curveGraph.Q e)
    omega

theorem transcriptPrefix_mem (e : LatticeHalfEdge) (m : Nat) (q : Query) :
    q ∈ transcriptPrefix R o e m ↔
      ∃ n, n < m ∧ q ∈ (lookupTile2Q R o ((lookupTiling2 R o).curveGraph.power n e).cell).2 := by
  unfold transcriptPrefix
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, hq⟩
    obtain ⟨n, hn, rfl⟩ := (statesPrefix_mem _ e m s).mp hs
    exact ⟨n, hn, hq⟩
  · rintro ⟨n, hn, hq⟩
    exact ⟨_, (statesPrefix_mem _ e m _).mpr ⟨n, hn, rfl⟩, hq⟩

/-- **Lawful access**: every question of a transcript prefix is a rotor question outside the old material. -/
theorem transcriptPrefix_rotorOutside (e : LatticeHalfEdge) (m : Nat) :
    ∀ q ∈ transcriptPrefix R o e m, q.RotorOutside R := by
  intro q hq
  obtain ⟨n, _, hq'⟩ := (transcriptPrefix_mem R o e m q).mp hq
  exact lookupTile2Q_rotorOutside R o _ q hq'

theorem transcriptPrefix_lawful (e : LatticeHalfEdge) (m : Nat) : ∀ q ∈ transcriptPrefix R o e m, q.Lawful R :=
  fun q hq => Query.lawful_of_rotorOutside R q (transcriptPrefix_rotorOutside R o e m q hq)

/-- The cells of the rotor questions of a transcript (one entry per EVENT). -/
def queriedCells : List Query → List Cell
  | [] => []
  | .rotor x _ :: qs => x :: queriedCells qs
  | .vis _ _ :: qs => queriedCells qs

theorem queriedCells_length_le : ∀ qs : List Query, (queriedCells qs).length ≤ qs.length
  | [] => Nat.le_refl 0
  | .rotor x _ :: qs => by
    show (queriedCells qs).length + 1 ≤ qs.length + 1
    have := queriedCells_length_le qs
    omega
  | .vis _ _ :: qs => by
    show (queriedCells qs).length ≤ qs.length + 1
    have := queriedCells_length_le qs
    omega

/-- Distinct queried cells are at most the query events: the two counts are different. -/
theorem queriedCells_dedup_le (qs : List Query) : (dedup (queriedCells qs)).length ≤ qs.length :=
  Nat.le_trans (dedup_length_le _) (queriedCells_length_le qs)

/-! ## The traversal -/

/-- The bounded traversal from the directed state `e` with the initial state `e₀`: at each state one lookup
(recorded with the state), the advance through the looked-up tile mate and the crossing, the closure test
against `e₀`; exhaustion at zero fuel without a lookup. -/
noncomputable def traverse2From (e₀ : LatticeHalfEdge) : Nat → LatticeHalfEdge → List Visit → CompResult
  | 0, e, path => ⟨.exhausted e, path, []⟩
  | fuel + 1, e, path =>
    if cross ⟨e.cell, (lookupTile2Q R o e.cell).1.mate e.side⟩ = e₀ then
      ⟨.closed, ⟨e, (lookupTile2Q R o e.cell).1⟩ :: path, (lookupTile2Q R o e.cell).2⟩
    else
      ⟨(traverse2From e₀ fuel (cross ⟨e.cell, (lookupTile2Q R o e.cell).1.mate e.side⟩)
          (⟨e, (lookupTile2Q R o e.cell).1⟩ :: path)).outcome,
        (traverse2From e₀ fuel (cross ⟨e.cell, (lookupTile2Q R o e.cell).1.mate e.side⟩)
          (⟨e, (lookupTile2Q R o e.cell).1⟩ :: path)).path,
        (lookupTile2Q R o e.cell).2 ++
          (traverse2From e₀ fuel (cross ⟨e.cell, (lookupTile2Q R o e.cell).1.mate e.side⟩)
            (⟨e, (lookupTile2Q R o e.cell).1⟩ :: path)).transcript⟩

/-- Entry-side normalisation of a named start under the looked-up T_{i+2} tile, with its questions: an entry
half-edge is kept and nothing is asked; an exit half-edge is replaced by its in-cell mate (the same tile
arc), one lookup. -/
noncomputable def normalise2Q (p : LatticeHalfEdge) : LatticeHalfEdge × List Query :=
  if TruchetOrientation.isEntry p = true then (p, [])
  else (⟨p.cell, (lookupTile2Q R o p.cell).1.mate p.side⟩, (lookupTile2Q R o p.cell).2)

/-- The public companion tracer: normalise the start, trace, prepend the normalisation's questions. -/
noncomputable def traceCompanion (p₀ : LatticeHalfEdge) (fuel : Nat) : CompResult :=
  ⟨(traverse2From R o (normalise2Q R o p₀).1 fuel (normalise2Q R o p₀).1 []).outcome,
    (traverse2From R o (normalise2Q R o p₀).1 fuel (normalise2Q R o p₀).1 []).path,
    (normalise2Q R o p₀).2 ++ (traverse2From R o (normalise2Q R o p₀).1 fuel (normalise2Q R o p₀).1 []).transcript⟩

/-! ### Normalisation -/

theorem normalise2Q_of_entry (p : LatticeHalfEdge) (h : TruchetOrientation.isEntry p = true) :
    normalise2Q R o p = (p, []) := by
  simp only [normalise2Q, h, ↓reduceIte]

theorem normalise2Q_of_exit (p : LatticeHalfEdge) (h : ¬ TruchetOrientation.isEntry p = true) :
    normalise2Q R o p = (⟨p.cell, (lookupTile2Q R o p.cell).1.mate p.side⟩, (lookupTile2Q R o p.cell).2) := by
  simp only [normalise2Q, h, Bool.false_eq_true, ↓reduceIte]

theorem normalise2Q_entry (p : LatticeHalfEdge) : TruchetOrientation.isEntry (normalise2Q R o p).1 = true := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise2Q_of_entry R o p h]
    exact h
  · rw [normalise2Q_of_exit R o p h]
    show TruchetOrientation.isEntry ⟨p.cell, (lookupTile2Q R o p.cell).1.mate p.side⟩ = true
    rw [lookupTile2Q_fst]
    show TruchetOrientation.isEntry ((lookupTiling2 R o).internal p) = true
    rw [TruchetOrientation.internal_entry]
    cases hh : TruchetOrientation.isEntry p
    · rfl
    · exact absurd hh h

theorem normalise2Q_cell (p : LatticeHalfEdge) : (normalise2Q R o p).1.cell = p.cell := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise2Q_of_entry R o p h]
  · rw [normalise2Q_of_exit R o p h]

/-- Normalisation keeps the curve of the lookup tiling (the same tile arc). -/
theorem normalise2Q_connected (p : LatticeHalfEdge) :
    (lookupTiling2 R o).CurveConnected p (normalise2Q R o p).1 := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise2Q_of_entry R o p h]
    exact .refl _
  · rw [normalise2Q_of_exit R o p h]
    show (lookupTiling2 R o).CurveConnected p ⟨p.cell, (lookupTile2Q R o p.cell).1.mate p.side⟩
    rw [lookupTile2Q_fst]
    exact (AlternatingGraph.Connected.refl (G := (lookupTiling2 R o).curveGraph) p).repairing

theorem normalise2Q_rotorOutside (p : LatticeHalfEdge) : ∀ q ∈ (normalise2Q R o p).2, q.RotorOutside R := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise2Q_of_entry R o p h]
    intro q hq
    cases hq
  · rw [normalise2Q_of_exit R o p h]
    exact lookupTile2Q_rotorOutside R o p.cell

theorem normalise2Q_length (p : LatticeHalfEdge) : (normalise2Q R o p).2.length ≤ 1 := by
  by_cases h : TruchetOrientation.isEntry p = true
  · rw [normalise2Q_of_entry R o p h]
    show ([] : List Query).length ≤ 1
    decide
  · rw [normalise2Q_of_exit R o p h]
    exact lookupTile2Q_length R o p.cell

theorem normalise2Q_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (p : LatticeHalfEdge)
    (h : ∀ q ∈ (normalise2Q R o p).2, q.AgreesRotor R o') : normalise2Q R o' p = normalise2Q R o p := by
  by_cases hp : TruchetOrientation.isEntry p = true
  · rw [normalise2Q_of_entry R o p hp, normalise2Q_of_entry R o' p hp]
  · rw [normalise2Q_of_exit R o p hp] at h ⊢
    rw [normalise2Q_of_exit R o' p hp, lookupTile2Q_det R o o' p.cell h]

/-- The public tracer from an entry start is the generic traversal from it, with no normalisation question. -/
theorem traceCompanion_of_entry (p₀ : LatticeHalfEdge) (h : TruchetOrientation.isEntry p₀ = true) (fuel : Nat) :
    traceCompanion R o p₀ fuel = traverse2From R o p₀ fuel p₀ [] := by
  unfold traceCompanion
  rw [normalise2Q_of_entry R o p₀ h]
  rfl

/-! ### Case equations -/

theorem traverse2From_zero (e₀ e : LatticeHalfEdge) (path : List Visit) :
    traverse2From R o e₀ 0 e path = ⟨.exhausted e, path, []⟩ := rfl

theorem traverse2From_closed (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit)
    (hc : (lookupTiling2 R o).curveGraph.Q e = e₀) :
    traverse2From R o e₀ (fuel + 1) e path = ⟨.closed, visitOf R o e :: path, (lookupTile2Q R o e.cell).2⟩ := by
  have hc' : (cross ⟨e.cell, (lookupTile2Q R o e.cell).1.mate e.side⟩ = e₀) = True :=
    eq_true (by rw [lookupTile2Q_step]; exact hc)
  simp only [traverse2From, hc', ↓reduceIte]
  show (⟨.closed, ⟨e, (lookupTile2Q R o e.cell).1⟩ :: path, _⟩ : CompResult) = ⟨.closed, ⟨e, lookupTiling2 R o e.cell⟩ :: path, _⟩
  rw [lookupTile2Q_fst]

theorem traverse2From_cont (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit)
    (hc : (lookupTiling2 R o).curveGraph.Q e ≠ e₀) :
    traverse2From R o e₀ (fuel + 1) e path =
      ⟨(traverse2From R o e₀ fuel ((lookupTiling2 R o).curveGraph.Q e) (visitOf R o e :: path)).outcome,
        (traverse2From R o e₀ fuel ((lookupTiling2 R o).curveGraph.Q e) (visitOf R o e :: path)).path,
        (lookupTile2Q R o e.cell).2 ++
          (traverse2From R o e₀ fuel ((lookupTiling2 R o).curveGraph.Q e) (visitOf R o e :: path)).transcript⟩ := by
  have hc' : (cross ⟨e.cell, (lookupTile2Q R o e.cell).1.mate e.side⟩ = e₀) = False :=
    eq_false (by rw [lookupTile2Q_step]; exact hc)
  simp only [traverse2From, hc', ↓reduceIte]
  have hv : (⟨e, (lookupTile2Q R o e.cell).1⟩ : Visit) = visitOf R o e := by
    unfold visitOf
    rw [lookupTile2Q_fst]
  rw [lookupTile2Q_step, hv]

/-! ### The exact path, transcript and terminal relation -/

/-- The terminal relation: the number m of recorded visits against the outcome — closed ⇔ m is the first
positive return to `e₀` within the fuel; exhausted ⇔ m = fuel with no return within the fuel. -/
def Terminal2 (T : Configuration) (e₀ e : LatticeHalfEdge) (fuel : Nat) : CompOutcome → Nat → Prop
  | .closed, m => 0 < m ∧ m ≤ fuel ∧ T.curveGraph.power m e = e₀ ∧
      ∀ k, 0 < k → k < m → T.curveGraph.power k e ≠ e₀
  | .exhausted e', m => m = fuel ∧ e' = T.curveGraph.power fuel e ∧
      ∀ k, 0 < k → k ≤ fuel → T.curveGraph.power k e ≠ e₀

theorem traverse2From_exact (e₀ : LatticeHalfEdge) : ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit),
    ∃ m, (traverse2From R o e₀ fuel e path).path = (visitPrefix R o e m).reverse ++ path ∧
      (traverse2From R o e₀ fuel e path).transcript = transcriptPrefix R o e m ∧
      Terminal2 (lookupTiling2 R o) e₀ e fuel (traverse2From R o e₀ fuel e path).outcome m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [traverse2From_zero]
      rfl
    · rw [traverse2From_zero]
      rfl
    · rw [traverse2From_zero]
      show 0 = 0 ∧ e = (lookupTiling2 R o).curveGraph.power 0 e ∧
        ∀ k, 0 < k → k ≤ 0 → (lookupTiling2 R o).curveGraph.power k e ≠ e₀
      exact ⟨rfl, rfl, fun k hk hk0 => absurd hk0 (by omega)⟩
  | succ fuel ih =>
    intro e path
    by_cases hc : (lookupTiling2 R o).curveGraph.Q e = e₀
    · refine ⟨1, ?_, ?_, ?_⟩
      · rw [traverse2From_closed R o e₀ fuel e path hc]
        rfl
      · rw [traverse2From_closed R o e₀ fuel e path hc]
        show (lookupTile2Q R o e.cell).2 = (lookupTile2Q R o e.cell).2 ++ []
        rw [List.append_nil]
      · rw [traverse2From_closed R o e₀ fuel e path hc]
        show 0 < 1 ∧ 1 ≤ fuel + 1 ∧ (lookupTiling2 R o).curveGraph.power 1 e = e₀ ∧
          ∀ k, 0 < k → k < 1 → (lookupTiling2 R o).curveGraph.power k e ≠ e₀
        exact ⟨by omega, by omega, hc, fun k hk hk1 => absurd hk1 (by omega)⟩
    · rw [traverse2From_cont R o e₀ fuel e path hc]
      obtain ⟨m, hpath, htr, hterm⟩ := ih ((lookupTiling2 R o).curveGraph.Q e) (visitOf R o e :: path)
      refine ⟨m + 1, ?_, ?_, ?_⟩
      · show (traverse2From R o e₀ fuel _ _).path = _
        rw [hpath, visitPrefix_succ, List.reverse_cons, List.append_assoc]
        rfl
      · show (lookupTile2Q R o e.cell).2 ++ (traverse2From R o e₀ fuel _ _).transcript = _
        rw [htr, transcriptPrefix_succ]
      · show Terminal2 (lookupTiling2 R o) e₀ e (fuel + 1) (traverse2From R o e₀ fuel _ _).outcome (m + 1)
        cases hout : (traverse2From R o e₀ fuel ((lookupTiling2 R o).curveGraph.Q e) (visitOf R o e :: path)).outcome with
        | closed =>
          rw [hout] at hterm
          obtain ⟨hm0, hmf, hper, hmin⟩ := hterm
          show 0 < m + 1 ∧ m + 1 ≤ fuel + 1 ∧ (lookupTiling2 R o).curveGraph.power (m + 1) e = e₀ ∧
            ∀ k, 0 < k → k < m + 1 → (lookupTiling2 R o).curveGraph.power k e ≠ e₀
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [(lookupTiling2 R o).curveGraph.power_succ_right]
            exact hper
          · intro k hk hkm
            cases k with
            | zero => exact absurd hk (by omega)
            | succ j =>
              rw [(lookupTiling2 R o).curveGraph.power_succ_right]
              cases j with
              | zero => exact hc
              | succ j => exact hmin (j + 1) (by omega) (by omega)
        | exhausted e' =>
          rw [hout] at hterm
          obtain ⟨hmf, he', hno⟩ := hterm
          show m + 1 = fuel + 1 ∧ e' = (lookupTiling2 R o).curveGraph.power (fuel + 1) e ∧
            ∀ k, 0 < k → k ≤ fuel + 1 → (lookupTiling2 R o).curveGraph.power k e ≠ e₀
          refine ⟨by omega, ?_, ?_⟩
          · rw [he', (lookupTiling2 R o).curveGraph.power_succ_right]
          · intro k hk hkf
            cases k with
            | zero => exact absurd hk (by omega)
            | succ j =>
              rw [(lookupTiling2 R o).curveGraph.power_succ_right]
              cases j with
              | zero => exact hc
              | succ j => exact hno (j + 1) (by omega) (by omega)

/-- A closed traversal returned to `e₀` for the first time after m advances within the fuel, recording
exactly the visits of the m states before the return. -/
theorem traverse2From_closed_spec (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit)
    (h : (traverse2From R o e₀ fuel e path).outcome = .closed) :
    ∃ m, 0 < m ∧ m ≤ fuel ∧ (lookupTiling2 R o).curveGraph.power m e = e₀ ∧
      (∀ k, 0 < k → k < m → (lookupTiling2 R o).curveGraph.power k e ≠ e₀) ∧
      (traverse2From R o e₀ fuel e path).path = (visitPrefix R o e m).reverse ++ path ∧
      (traverse2From R o e₀ fuel e path).transcript = transcriptPrefix R o e m := by
  obtain ⟨m, hpath, htr, hterm⟩ := traverse2From_exact R o e₀ fuel e path
  rw [h] at hterm
  obtain ⟨hm0, hmf, hper, hmin⟩ := hterm
  exact ⟨m, hm0, hmf, hper, hmin, hpath, htr⟩

/-- **An exhausted traversal is explicitly partial**: it recorded exactly `fuel` visits, stopped at Q^fuel e,
and made no positive return within the fuel. -/
theorem traverse2From_exhausted_spec (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit)
    (e' : LatticeHalfEdge) (h : (traverse2From R o e₀ fuel e path).outcome = .exhausted e') :
    e' = (lookupTiling2 R o).curveGraph.power fuel e ∧
      (traverse2From R o e₀ fuel e path).path = (visitPrefix R o e fuel).reverse ++ path ∧
      (traverse2From R o e₀ fuel e path).transcript = transcriptPrefix R o e fuel ∧
      ∀ k, 0 < k → k ≤ fuel → (lookupTiling2 R o).curveGraph.power k e ≠ e₀ := by
  obtain ⟨m, hpath, htr, hterm⟩ := traverse2From_exact R o e₀ fuel e path
  rw [h] at hterm
  obtain ⟨hmf, he', hno⟩ := hterm
  subst hmf
  exact ⟨he', hpath, htr, hno⟩

theorem traverse2From_exhausted_length (e₀ : LatticeHalfEdge) (fuel : Nat) (e e' : LatticeHalfEdge)
    (h : (traverse2From R o e₀ fuel e []).outcome = .exhausted e') :
    (traverse2From R o e₀ fuel e []).path.length = fuel := by
  obtain ⟨_, hpath, _, _⟩ := traverse2From_exhausted_spec R o e₀ fuel e [] e' h
  rw [hpath, List.append_nil, List.length_reverse, visitPrefix_length]

/-! ### Step invariants -/

/-- **Provenance**: every recorded visit is in the incoming path or is the visit of a directed state Q^n e
reached within the fuel. -/
theorem traverse2From_mem (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (v : Visit)
    (hv : v ∈ (traverse2From R o e₀ fuel e path).path) :
    v ∈ path ∨ ∃ n, n ≤ fuel ∧ v = visitOf R o ((lookupTiling2 R o).curveGraph.power n e) := by
  obtain ⟨m, hpath, _, hterm⟩ := traverse2From_exact R o e₀ fuel e path
  have hmf : m ≤ fuel := by
    cases hout : (traverse2From R o e₀ fuel e path).outcome with
    | closed => rw [hout] at hterm; exact hterm.2.1
    | exhausted e' =>
      rw [hout] at hterm
      obtain ⟨hmf, _, _⟩ := hterm
      omega
  rw [hpath, List.mem_append, List.mem_reverse] at hv
  rcases hv with hv | hv
  · obtain ⟨n, hn, rfl⟩ := (visitPrefix_mem R o e m v).mp hv
    exact Or.inr ⟨n, by omega, rfl⟩
  · exact Or.inl hv

/-- **Recorded-geometry provenance**: the tile of every recorded visit is the lookup tiling's tile at its
cell — the stored arc `Visit.arc` is built from the recorded geometry, no reread. -/
theorem traverse2From_tile (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (v : Visit)
    (hv : v ∈ (traverse2From R o e₀ fuel e path).path) : v ∈ path ∨ v.tile = lookupTiling2 R o v.state.cell := by
  rcases traverse2From_mem R o e₀ fuel e path v hv with h | ⟨n, _, rfl⟩
  · exact Or.inl h
  · exact Or.inr rfl

/-- **Entry status**: every recorded state has the entry status of the start. -/
theorem traverse2From_entry (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (v : Visit)
    (hv : v ∈ (traverse2From R o e₀ fuel e path).path) :
    v ∈ path ∨ TruchetOrientation.isEntry v.state = TruchetOrientation.isEntry e := by
  rcases traverse2From_mem R o e₀ fuel e path v hv with h | ⟨n, _, rfl⟩
  · exact Or.inl h
  · right
    show TruchetOrientation.isEntry ((lookupTiling2 R o).curveGraph.power n e) = _
    rw [TruchetOrientation.power_entry]

/-- **Fuel accounting**: at most `fuel` visits are recorded, and the transcript has at most one event per
recorded visit. -/
theorem traverse2From_length (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) :
    ∃ m, m ≤ fuel ∧ (traverse2From R o e₀ fuel e path).path.length = m + path.length ∧
      (traverse2From R o e₀ fuel e path).transcript.length ≤ m := by
  obtain ⟨m, hpath, htr, hterm⟩ := traverse2From_exact R o e₀ fuel e path
  have hmf : m ≤ fuel := by
    cases hout : (traverse2From R o e₀ fuel e path).outcome with
    | closed => rw [hout] at hterm; exact hterm.2.1
    | exhausted e' =>
      rw [hout] at hterm
      obtain ⟨hmf, _, _⟩ := hterm
      omega
  refine ⟨m, hmf, ?_, ?_⟩
  · rw [hpath, List.length_append, List.length_reverse, visitPrefix_length]
  · rw [htr]
    exact transcriptPrefix_length_le R o e m

theorem traverse2From_rotorOutside (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) :
    ∀ q ∈ (traverse2From R o e₀ fuel e path).transcript, q.RotorOutside R := by
  obtain ⟨m, _, htr, _⟩ := traverse2From_exact R o e₀ fuel e path
  rw [htr]
  exact transcriptPrefix_rotorOutside R o e m

/-- **Stability**: a closed traversal is reproduced verbatim at any larger fuel. -/
theorem traverse2From_stable (e₀ : LatticeHalfEdge) (fuel fuel' : Nat) (hle : fuel ≤ fuel') (e : LatticeHalfEdge)
    (path : List Visit) (h : (traverse2From R o e₀ fuel e path).outcome = .closed) :
    traverse2From R o e₀ fuel' e path = traverse2From R o e₀ fuel e path := by
  obtain ⟨m, hm0, hmf, hper, hmin, hpath, htr⟩ := traverse2From_closed_spec R o e₀ fuel e path h
  obtain ⟨m', hpath', htr', hterm'⟩ := traverse2From_exact R o e₀ fuel' e path
  cases hout : (traverse2From R o e₀ fuel' e path).outcome with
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

theorem traverse2From_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (e₀ : LatticeHalfEdge) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit),
    (∀ q ∈ (traverse2From R o e₀ fuel e path).transcript, q.AgreesRotor R o') →
    traverse2From R o' e₀ fuel e path = traverse2From R o e₀ fuel e path := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path _
    rw [traverse2From_zero, traverse2From_zero]
  | succ fuel ih =>
    intro e path h
    by_cases hc : (lookupTiling2 R o).curveGraph.Q e = e₀
    · rw [traverse2From_closed R o e₀ fuel e path hc] at h
      have hl := lookupTile2Q_det R o o' e.cell h
      have hc' : (lookupTiling2 R o').curveGraph.Q e = e₀ := by
        rw [← lookupTile2Q_step, hl, lookupTile2Q_step]
        exact hc
      rw [traverse2From_closed R o' e₀ fuel e path hc', traverse2From_closed R o e₀ fuel e path hc]
      show (⟨.closed, ⟨e, lookupTiling2 R o' e.cell⟩ :: path, (lookupTile2Q R o' e.cell).2⟩ : CompResult) =
        ⟨.closed, ⟨e, lookupTiling2 R o e.cell⟩ :: path, (lookupTile2Q R o e.cell).2⟩
      rw [← lookupTile2Q_fst, ← lookupTile2Q_fst, hl]
    · rw [traverse2From_cont R o e₀ fuel e path hc] at h
      have hq : ∀ q ∈ (lookupTile2Q R o e.cell).2, q.AgreesRotor R o' :=
        fun q hq => h q (List.mem_append.mpr (Or.inl hq))
      have hrest : ∀ q ∈ (traverse2From R o e₀ fuel ((lookupTiling2 R o).curveGraph.Q e) (visitOf R o e :: path)).transcript,
          q.AgreesRotor R o' :=
        fun q hq => h q (List.mem_append.mpr (Or.inr hq))
      have hl := lookupTile2Q_det R o o' e.cell hq
      have hQ : (lookupTiling2 R o').curveGraph.Q e = (lookupTiling2 R o).curveGraph.Q e := by
        rw [← lookupTile2Q_step, ← lookupTile2Q_step, hl]
      have hc' : (lookupTiling2 R o').curveGraph.Q e ≠ e₀ := by
        rw [hQ]
        exact hc
      have hv : visitOf R o' e = visitOf R o e := by
        show (⟨e, lookupTiling2 R o' e.cell⟩ : Visit) = ⟨e, lookupTiling2 R o e.cell⟩
        rw [← lookupTile2Q_fst, ← lookupTile2Q_fst, hl]
      rw [traverse2From_cont R o' e₀ fuel e path hc', traverse2From_cont R o e₀ fuel e path hc, hQ, hv, hl,
        ih _ _ hrest]

/-- **Finite-footprint determinism of the public tracer**: an oracle that returns the recorded answers on
the recorded questions of one execution gives the same outcome, path (with tiles) and transcript. -/
theorem traceCompanion_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (p₀ : LatticeHalfEdge) (fuel : Nat)
    (h : ∀ q ∈ (traceCompanion R o p₀ fuel).transcript, q.AgreesRotor R o') :
    traceCompanion R o' p₀ fuel = traceCompanion R o p₀ fuel := by
  have hn : ∀ q ∈ (normalise2Q R o p₀).2, q.AgreesRotor R o' :=
    fun q hq => h q (List.mem_append.mpr (Or.inl hq))
  have hrest : ∀ q ∈ (traverse2From R o (normalise2Q R o p₀).1 fuel (normalise2Q R o p₀).1 []).transcript,
      q.AgreesRotor R o' :=
    fun q hq => h q (List.mem_append.mpr (Or.inr hq))
  have hN := normalise2Q_det R o o' p₀ hn
  unfold traceCompanion
  rw [hN, traverse2From_det R o o' _ fuel _ [] hrest]

/-! ### Completeness in the lookup tiling -/

/-- With fuel at least a minimal positive period of `e₀` in the lookup tiling, the traversal from `e₀` is
closed and records exactly that period. -/
theorem traverse2From_complete (e₀ : LatticeHalfEdge) (L : CurvePeriod (lookupTiling2 R o) e₀) (fuel : Nat)
    (hf : L.length ≤ fuel) :
    traverse2From R o e₀ fuel e₀ [] =
      ⟨.closed, (visitPrefix R o e₀ L.length).reverse, transcriptPrefix R o e₀ L.length⟩ := by
  obtain ⟨m, hpath, htr, hterm⟩ := traverse2From_exact R o e₀ fuel e₀ []
  cases hout : (traverse2From R o e₀ fuel e₀ []).outcome with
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
