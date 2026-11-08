import TurmiteLean.Parity.SymbolTable
import TurmiteLean.Parity.ReplayTraversal

/-!
# Effective curve tracing, item 2: tracing a frozen curve over the constructed tiles

Item 2 of the m6-curve-tracing commission. The tracer is the reviewed table replay `replayFrom` (unchanged) over a
TOTAL table built from finite symbol data:

* `tableTile F x := Tile.ofRotor (oddColour x) (rotorOf (tableSymbols F x))`: each tile is constructed directly from
  the decoded symbol and the public tile rule; it is the frozen tile `tiling (tableSymbols F) x` (`tableTile_eq`).
* `tableTiles F := fun x => some (tableTile F x)`: every cell carries its tile. The support cover is NOT a
  confinement domain: a curve may leave the cover, and outside it the decoded symbol is known to be blank, so the
  tile there is known too. No first-exit stopping rule is used. The reviewed result type has a missing-geometry
  branch; for this total table it is impossible (`tableTraceFrom_not_missing`), so every outcome is closed or
  exhausted (`tableTraceFrom_outcome`).
* `tableTraceFrom F e₀ fuel e path` is `replayFrom (tableTiles F) e₀ fuel e path`, `tableTrace F e₀ fuel` its run from
  `e₀` with the empty path, and the origin wrapper `tableOriginTrace F fuel` starts at the reviewed `axisEdge`. The
  only inputs are the table, a public `fuel` and the initial half-edge of the generic helper.

**Ordering convention.** `path` is NEWEST FIRST: the head of the list is the last directed state recorded, and
`path.reverse` lists the directed states in traversal order Q⁰ e₀, Q¹ e₀, …, each with the tile of its cell
(`tableVisit`). Each step from a state e records the visit of e, then follows the frozen directed step
`Q e = cross ⟨e.cell, (tile of e.cell).mate e.side⟩` (`tableStep_eq_Q`). Closure is DIRECTED: the trace closes when
the next state equals the initial directed half-edge e₀ — a `LatticeHalfEdge`, never a cell — so a later passage
through the cell of e₀ along its other arc is a different directed state and the trace continues; cells may occur
twice, directed states never repeat within a period (`tableTrace_nodup_of_period`). The closing arrival at e₀ is not
recorded again, so a closed path is exactly one directed period. Nothing is recorded at an exhausted state.

Proved: the frozen step and its iterates (`tableStep_eq_Q`, `tableStepIter_eq_power`); the case equations; step
provenance (`tableTraceFrom_mem`, and the sharp `tableTraceFrom_mem_lt`: every recorded visit is the visit of the
n-th iterate for some n below the fuel); captured-tile correctness (`tableTrace_tile`); entry orientation
(`tableTraceFrom_entry`, `tableTrace_entry`); fuel accounting (`tableTraceFrom_length`,
`tableTraceFrom_exhausted_spec`); exhaustion with the captured partial path retained, which is exactly the first
`fuel` directed states (`tableTrace_exhausted_eq`, `tableTrace_exhausted_path`); the closure specifications
(`tableTraceFrom_closed_spec`, `tableTrace_closed_iff`: closed iff some positive n ≤ fuel returns to e₀, and
`tableTrace_closed_first_return`: the recorded length is the first positive return); the period theorems
(`tableTraceFrom_period`, `tableTrace_closed_of_period`, `tableTrace_path_of_period`, `tableTrace_nodup_of_period`,
for any `CurvePeriod` of the frozen tiling, which enters only as a proof object); stability of a closed result under
larger fuel (`tableTraceFrom_stable`, `tableTrace_stable`, `tableTrace_closed_fuel_eq`); termination for every table
and base (`tableTrace_exists_fuel`, `tableTrace_eventually_stable`: the minimal positive period is derived inside the
proof from the representation's finite rotor support); extensionality in the decoded field (`tableTrace_ext`).
-/

namespace TurmiteLean.Parity

/-- **The tile of a cell**, constructed from its decoded symbol by the public tile rule `Tile.ofRotor`. -/
def tableTile (F : SymbolTable) (x : Cell) : Tile := Tile.ofRotor (oddColour x) (rotorOf (tableSymbols F x))

/-- The constructed tile is the frozen tile of the decoded field. -/
theorem tableTile_eq (F : SymbolTable) (x : Cell) : tableTile F x = tiling (tableSymbols F) x := rfl

/-- **The total captured table**: every cell carries its constructed tile (the cover confines nothing). -/
def tableTiles (F : SymbolTable) : Cell → Option Tile := fun x => some (tableTile F x)

theorem tableTiles_some (F : SymbolTable) (x : Cell) : tableTiles F x = some (tableTile F x) := rfl

/-- The recorded visit of a directed state: the state with the constructed tile of its cell. -/
def tableVisit (F : SymbolTable) (q : LatticeHalfEdge) : Visit := ⟨q, tableTile F q.cell⟩

/-- **The generic tracer**: the reviewed table replay over the total table, from the directed state `e` with the
recorded visits `path` (newest first), closing at the first return to `e₀`. -/
def tableTraceFrom (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) :
    ReplayResult :=
  replayFrom (tableTiles F) e₀ fuel e path

/-- The trace of the curve through `e₀`, from `e₀` with the empty path, with the public fuel. -/
def tableTrace (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) : ReplayResult :=
  replay (tableTiles F) e₀ fuel

/-- **The origin wrapper**: the trace through the axis edge. -/
def tableOriginTrace (F : SymbolTable) (fuel : Nat) : ReplayResult := tableTrace F axisEdge fuel

/-! ## The frozen step -/

/-- **The constructed step is the frozen step** `Q` of the frozen tiling of the decoded field. -/
theorem tableStep_eq_Q (F : SymbolTable) (e : LatticeHalfEdge) :
    stepTable (tableTiles F) e = some ((tiling (tableSymbols F)).curveGraph.Q e) := by
  rw [stepTable_some (tableTiles F) e (tableTile F e.cell) (tableTiles_some F e.cell)]
  rfl

/-- The iterated constructed step is the iterate of the frozen step (never `none`). -/
theorem tableStepIter_eq_power (F : SymbolTable) :
    ∀ (n : Nat) (e : LatticeHalfEdge),
      stepIterT (tableTiles F) n e = some ((tiling (tableSymbols F)).curveGraph.power n e) := by
  intro n
  induction n with
  | zero => intro e; rfl
  | succ n ih =>
    intro e
    rw [stepIterT_succ_some (tableTiles F) n e _ (tableStep_eq_Q F e), ih,
      (tiling (tableSymbols F)).curveGraph.power_succ_right n e]

/-! ## Case equations -/

theorem tableTraceFrom_zero (F : SymbolTable) (e₀ e : LatticeHalfEdge) (path : List Visit) :
    tableTraceFrom F e₀ 0 e path = ⟨.exhausted e, path⟩ := rfl

/-- Directed closure: the next state is the initial directed half-edge. -/
theorem tableTraceFrom_closed (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (path : List Visit) (hc : (tiling (tableSymbols F)).curveGraph.Q e = e₀) :
    tableTraceFrom F e₀ (fuel + 1) e path = ⟨.closed, tableVisit F e :: path⟩ :=
  replayFrom_closed (tableTiles F) e₀ fuel e path (tableTile F e.cell) (tableTiles_some F e.cell) hc

/-- Continuation: the next state is a different directed half-edge (even in the cell of `e₀`). -/
theorem tableTraceFrom_cont (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (path : List Visit) (hc : (tiling (tableSymbols F)).curveGraph.Q e ≠ e₀) :
    tableTraceFrom F e₀ (fuel + 1) e path =
      tableTraceFrom F e₀ fuel ((tiling (tableSymbols F)).curveGraph.Q e) (tableVisit F e :: path) :=
  replayFrom_cont (tableTiles F) e₀ fuel e path (tableTile F e.cell) (tableTiles_some F e.cell) hc

/-- **The missing-geometry branch is impossible** for the total table. -/
theorem tableTraceFrom_not_missing (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (path : List Visit) (e' : LatticeHalfEdge) : (tableTraceFrom F e₀ fuel e path).outcome ≠ .missing e' := by
  intro h
  have hn := (replayFrom_missing_spec (tableTiles F) e₀ fuel e path e' h).1
  rw [tableTiles_some] at hn
  cases hn

/-- Every outcome is a closure or an explicit exhaustion. -/
theorem tableTraceFrom_outcome (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (path : List Visit) :
    (tableTraceFrom F e₀ fuel e path).outcome = .closed ∨
      ∃ e', (tableTraceFrom F e₀ fuel e path).outcome = .exhausted e' := by
  cases h : (tableTraceFrom F e₀ fuel e path).outcome with
  | closed => exact Or.inl rfl
  | exhausted e' => exact Or.inr ⟨e', rfl⟩
  | missing e' => exact absurd h (tableTraceFrom_not_missing F e₀ fuel e path e')

/-! ## Provenance, tiles, entry status, fuel accounting -/

/-- **Step provenance** (from the reviewed `replayFrom_mem`): every recorded visit is in the incoming path, or its
state is an iterate of the frozen step within the fuel and its tile is the frozen tile of its cell. -/
theorem tableTraceFrom_mem (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (path : List Visit) (v : Visit) (hv : v ∈ (tableTraceFrom F e₀ fuel e path).path) :
    v ∈ path ∨ ((∃ n, n ≤ fuel ∧ v.state = (tiling (tableSymbols F)).curveGraph.power n e) ∧
      v.tile = tiling (tableSymbols F) v.state.cell) := by
  rcases replayFrom_mem (tableTiles F) e₀ fuel e path v hv with h | ⟨⟨n, hn, hs⟩, ht⟩
  · exact Or.inl h
  · rw [tableStepIter_eq_power] at hs
    rw [tableTiles_some] at ht
    exact Or.inr ⟨⟨n, hn, (Option.some.inj hs).symm⟩, (Option.some.inj ht).symm⟩

/-- **Sharp step provenance**: every newly recorded visit is the visit of the n-th iterate for some n below the
fuel. -/
theorem tableTraceFrom_mem_lt (F : SymbolTable) (e₀ : LatticeHalfEdge) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) (v : Visit),
      v ∈ (tableTraceFrom F e₀ fuel e path).path →
        v ∈ path ∨ ∃ n, n < fuel ∧ v = tableVisit F ((tiling (tableSymbols F)).curveGraph.power n e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e path v hv
    rw [tableTraceFrom_zero] at hv
    exact Or.inl hv
  | succ fuel ih =>
    intro e path v hv
    by_cases hc : (tiling (tableSymbols F)).curveGraph.Q e = e₀
    · rw [tableTraceFrom_closed F e₀ fuel e path hc] at hv
      rcases List.mem_cons.mp hv with h | h
      · exact Or.inr ⟨0, Nat.succ_pos fuel, h⟩
      · exact Or.inl h
    · rw [tableTraceFrom_cont F e₀ fuel e path hc] at hv
      rcases ih _ _ v hv with h | ⟨n, hn, hv'⟩
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr ⟨0, Nat.succ_pos fuel, h⟩
        · exact Or.inl h
      · refine Or.inr ⟨n + 1, by omega, ?_⟩
        rw [hv', (tiling (tableSymbols F)).curveGraph.power_succ_right n e]

/-- **Captured-tile correctness**: every recorded tile is the frozen tile of its state's cell. -/
theorem tableTrace_tile (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (v : Visit)
    (hv : v ∈ (tableTrace F e₀ fuel).path) : v.tile = tiling (tableSymbols F) v.state.cell := by
  rcases tableTraceFrom_mem F e₀ fuel e₀ [] v hv with h | ⟨_, ht⟩
  · cases h
  · exact ht

/-- **Entry orientation**: every newly recorded state has the entry status of the start. -/
theorem tableTraceFrom_entry (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (path : List Visit) (v : Visit) (hv : v ∈ (tableTraceFrom F e₀ fuel e path).path) :
    v ∈ path ∨ TruchetOrientation.isEntry v.state = TruchetOrientation.isEntry e :=
  replayFrom_entry (tableTiles F) e₀ fuel e path v hv

theorem tableTrace_entry (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (v : Visit)
    (hv : v ∈ (tableTrace F e₀ fuel).path) :
    TruchetOrientation.isEntry v.state = TruchetOrientation.isEntry e₀ := by
  rcases tableTraceFrom_entry F e₀ fuel e₀ [] v hv with h | h
  · cases h
  · exact h

/-- **Fuel accounting**: the newly recorded segment has at most `fuel` visits. -/
theorem tableTraceFrom_length (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (path : List Visit) : ∃ l, (tableTraceFrom F e₀ fuel e path).path = l ++ path ∧ l.length ≤ fuel :=
  replayFrom_length (tableTiles F) e₀ fuel e path

/-- **Exhaustion is explicit**: the reported state is the `fuel`-th iterate, and exactly `fuel` visits were
recorded. -/
theorem tableTraceFrom_exhausted_spec (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (path : List Visit) (e' : LatticeHalfEdge) (he : (tableTraceFrom F e₀ fuel e path).outcome = .exhausted e') :
    e' = (tiling (tableSymbols F)).curveGraph.power fuel e ∧
      (tableTraceFrom F e₀ fuel e path).path.length = path.length + fuel := by
  obtain ⟨hs, hl⟩ := replayFrom_exhausted_spec (tableTiles F) e₀ fuel e path e' he
  rw [tableStepIter_eq_power] at hs
  exact ⟨(Option.some.inj hs).symm, hl⟩

theorem tableTrace_exhausted_spec (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e' : LatticeHalfEdge)
    (he : (tableTrace F e₀ fuel).outcome = .exhausted e') :
    e' = (tiling (tableSymbols F)).curveGraph.power fuel e₀ ∧ (tableTrace F e₀ fuel).path.length = fuel := by
  obtain ⟨h1, h2⟩ := tableTraceFrom_exhausted_spec F e₀ fuel e₀ [] e' he
  exact ⟨h1, h2.trans (Nat.zero_add fuel)⟩

/-- **A closed trace** recorded a visit whose frozen step is the initial directed state. -/
theorem tableTraceFrom_closed_spec (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (path : List Visit) (hc : (tableTraceFrom F e₀ fuel e path).outcome = .closed) :
    ∃ v ∈ (tableTraceFrom F e₀ fuel e path).path, v.tile = tiling (tableSymbols F) v.state.cell ∧
      (tiling (tableSymbols F)).curveGraph.Q v.state = e₀ := by
  obtain ⟨v, hv, hg, hq⟩ := replayFrom_closed_spec (tableTiles F) e₀ fuel e path hc
  rw [tableTiles_some] at hg
  have ht : v.tile = tableTile F v.state.cell := (Option.some.inj hg).symm
  refine ⟨v, hv, ht, ?_⟩
  show cross ⟨v.state.cell, (tableTile F v.state.cell).mate v.state.side⟩ = e₀
  rw [← ht]
  exact hq

/-! ## Stability and extensionality -/

/-- **Stability**: a closed trace is reproduced verbatim at any larger fuel. -/
theorem tableTraceFrom_stable (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (path : List Visit) (fuel' : Nat) (hle : fuel ≤ fuel')
    (hc : (tableTraceFrom F e₀ fuel e path).outcome = .closed) :
    tableTraceFrom F e₀ fuel' e path = tableTraceFrom F e₀ fuel e path :=
  replayFrom_stable (tableTiles F) e₀ fuel e path fuel' hle hc

theorem tableTrace_stable (F : SymbolTable) (e₀ : LatticeHalfEdge) {fuel fuel' : Nat}
    (hc : (tableTrace F e₀ fuel).outcome = .closed) (hle : fuel ≤ fuel') :
    tableTrace F e₀ fuel' = tableTrace F e₀ fuel :=
  replayFrom_stable (tableTiles F) e₀ fuel e₀ [] fuel' hle hc

/-- Two closed traces of the same base, at any fuels, are the same result. -/
theorem tableTrace_closed_fuel_eq (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel fuel' : Nat)
    (hc : (tableTrace F e₀ fuel).outcome = .closed) (hc' : (tableTrace F e₀ fuel').outcome = .closed) :
    tableTrace F e₀ fuel = tableTrace F e₀ fuel' :=
  replayFrom_closed_fuel_eq (tableTiles F) e₀ fuel fuel' e₀ [] hc hc'

/-- The constructed tile is a function of the decoded symbol. -/
theorem tableTile_congr {F G : SymbolTable} (h : ∀ x, tableSymbols F x = tableSymbols G x) (x : Cell) :
    tableTile F x = tableTile G x := by
  show Tile.ofRotor (oddColour x) (rotorOf (tableSymbols F x)) = Tile.ofRotor (oddColour x) (rotorOf (tableSymbols G x))
  rw [h x]

/-- **Extensionality**: tables decoding to the same field trace identically. -/
theorem tableTraceFrom_ext (F G : SymbolTable) (h : ∀ x, tableSymbols F x = tableSymbols G x) (e₀ : LatticeHalfEdge)
    (fuel : Nat) (e : LatticeHalfEdge) (path : List Visit) :
    tableTraceFrom F e₀ fuel e path = tableTraceFrom G e₀ fuel e path :=
  replayFrom_ext (tableTiles F) (tableTiles G) (fun x => congrArg some (tableTile_congr h x)) e₀ fuel e path

theorem tableTrace_ext (F G : SymbolTable) (h : ∀ x, tableSymbols F x = tableSymbols G x) (e₀ : LatticeHalfEdge)
    (fuel : Nat) : tableTrace F e₀ fuel = tableTrace G e₀ fuel :=
  replay_ext (tableTiles F) (tableTiles G) (fun x => congrArg some (tableTile_congr h x)) e₀ fuel

/-! ## Orbit segments and the directed period -/

/-- The directed states Q^a e₀, …, Q^(b−1) e₀ of the frozen orbit of `e₀` in `T`, oldest first (a statement
device; no tracer reads it). -/
def orbitSegment (T : Configuration) (e₀ : LatticeHalfEdge) (a b : Nat) : List LatticeHalfEdge :=
  (List.range (b - a)).map (fun k => T.curveGraph.power (a + k) e₀)

theorem orbitSegment_cons (T : Configuration) (e₀ : LatticeHalfEdge) (a b : Nat) (h : a < b) :
    orbitSegment T e₀ a b = T.curveGraph.power a e₀ :: orbitSegment T e₀ (a + 1) b := by
  show (List.range (b - a)).map (fun k => T.curveGraph.power (a + k) e₀) =
    T.curveGraph.power a e₀ :: (List.range (b - (a + 1))).map (fun k => T.curveGraph.power (a + 1 + k) e₀)
  have hb : b - a = (b - (a + 1)) + 1 := by omega
  rw [hb, List.range_succ_eq_map, List.map_cons, List.map_map]
  show T.curveGraph.power (a + 0) e₀ :: _ = T.curveGraph.power a e₀ :: _
  rw [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro k _
  show T.curveGraph.power (a + (k + 1)) e₀ = T.curveGraph.power (a + 1 + k) e₀
  rw [show a + (k + 1) = a + 1 + k by omega]

theorem orbitSegment_zero (T : Configuration) (e₀ : LatticeHalfEdge) (L : Nat) :
    orbitSegment T e₀ 0 L = (List.range L).map (fun k => T.curveGraph.power k e₀) := by
  show (List.range (L - 0)).map (fun k => T.curveGraph.power (0 + k) e₀) = _
  rw [Nat.sub_zero]
  apply List.map_congr_left
  intro k _
  show T.curveGraph.power (0 + k) e₀ = T.curveGraph.power k e₀
  rw [Nat.zero_add]

theorem orbitSegment_length (T : Configuration) (e₀ : LatticeHalfEdge) (a b : Nat) :
    (orbitSegment T e₀ a b).length = b - a := by
  show ((List.range (b - a)).map (fun k => T.curveGraph.power (a + k) e₀)).length = b - a
  rw [List.length_map, List.length_range]

theorem orbitSegment_self (T : Configuration) (e₀ : LatticeHalfEdge) (a : Nat) : orbitSegment T e₀ a a = [] := by
  show (List.range (a - a)).map (fun k => T.curveGraph.power (a + k) e₀) = []
  rw [Nat.sub_self]
  rfl

/-- **The trace records the directed orbit and closes at the first positive return** — for any minimal positive
period `L` of the frozen orbit of `e₀`, which appears only as a proof object. -/
theorem tableTraceFrom_period (F : SymbolTable) {e₀ : LatticeHalfEdge}
    (L : CurvePeriod (tiling (tableSymbols F)) e₀) :
    ∀ (fuel n : Nat) (path : List Visit), n < L.length → L.length - n ≤ fuel →
      tableTraceFrom F e₀ fuel ((tiling (tableSymbols F)).curveGraph.power n e₀) path =
        ⟨.closed, ((orbitSegment (tiling (tableSymbols F)) e₀ n L.length).map (tableVisit F)).reverse ++ path⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro n path hn hf
    omega
  | succ fuel ih =>
    intro n path hn hf
    have hnext : (tiling (tableSymbols F)).curveGraph.Q ((tiling (tableSymbols F)).curveGraph.power n e₀) =
        (tiling (tableSymbols F)).curveGraph.power (n + 1) e₀ := rfl
    by_cases hc : n + 1 = L.length
    · have hclose : (tiling (tableSymbols F)).curveGraph.Q ((tiling (tableSymbols F)).curveGraph.power n e₀) = e₀ := by
        rw [hnext, hc]
        exact L.period
      rw [tableTraceFrom_closed F e₀ fuel _ path hclose, orbitSegment_cons _ e₀ n L.length hn, hc, orbitSegment_self]
      rfl
    · have hn1 : n + 1 < L.length := by omega
      have hne : (tiling (tableSymbols F)).curveGraph.Q ((tiling (tableSymbols F)).curveGraph.power n e₀) ≠ e₀ := by
        rw [hnext]
        exact L.not_base_of_lt (n + 1) (Nat.succ_pos n) hn1
      rw [tableTraceFrom_cont F e₀ fuel _ path hne, hnext,
        ih (n + 1) (tableVisit F ((tiling (tableSymbols F)).curveGraph.power n e₀) :: path) hn1 (by omega),
        orbitSegment_cons _ e₀ n L.length hn, List.map_cons, List.reverse_cons, List.append_assoc]
      rfl

/-- With fuel at least the period, the trace is closed with exactly one directed period recorded. -/
theorem tableTrace_closed_of_period (F : SymbolTable) {e₀ : LatticeHalfEdge}
    (L : CurvePeriod (tiling (tableSymbols F)) e₀) {fuel : Nat} (hf : L.length ≤ fuel) :
    tableTrace F e₀ fuel =
      ⟨.closed, ((orbitSegment (tiling (tableSymbols F)) e₀ 0 L.length).map (tableVisit F)).reverse⟩ := by
  have h := tableTraceFrom_period F L fuel 0 [] L.positive (by omega)
  rw [List.append_nil] at h
  exact h

/-- **A closed trace at ANY fuel is the first directed period**, oldest first, with the constructed tiles. -/
theorem tableTrace_path_of_period (F : SymbolTable) {e₀ : LatticeHalfEdge}
    (L : CurvePeriod (tiling (tableSymbols F)) e₀) {fuel : Nat} (hc : (tableTrace F e₀ fuel).outcome = .closed) :
    (tableTrace F e₀ fuel).path.reverse =
      (List.range L.length).map (fun k => tableVisit F ((tiling (tableSymbols F)).curveGraph.power k e₀)) := by
  have h2 := tableTrace_closed_of_period F L (Nat.le_refl L.length)
  have hc2 : (tableTrace F e₀ L.length).outcome = .closed := by rw [h2]
  rw [tableTrace_closed_fuel_eq F e₀ fuel L.length hc hc2, h2]
  show (((orbitSegment (tiling (tableSymbols F)) e₀ 0 L.length).map (tableVisit F)).reverse).reverse = _
  rw [List.reverse_reverse, orbitSegment_zero, List.map_map]
  rfl

theorem tableTrace_length_of_period (F : SymbolTable) {e₀ : LatticeHalfEdge}
    (L : CurvePeriod (tiling (tableSymbols F)) e₀) {fuel : Nat} (hc : (tableTrace F e₀ fuel).outcome = .closed) :
    (tableTrace F e₀ fuel).path.length = L.length := by
  rw [← List.length_reverse, tableTrace_path_of_period F L hc, List.length_map, List.length_range]

/-- **No repeated directed states** in a closed trace (and hence no repeated visits); cells may still repeat. -/
theorem tableTrace_nodup_of_period (F : SymbolTable) {e₀ : LatticeHalfEdge}
    (L : CurvePeriod (tiling (tableSymbols F)) e₀) {fuel : Nat} (hc : (tableTrace F e₀ fuel).outcome = .closed) :
    ((tableTrace F e₀ fuel).path.map Visit.state).Nodup ∧ (tableTrace F e₀ fuel).path.Nodup := by
  have hstates : ((tableTrace F e₀ fuel).path.map Visit.state).Nodup := by
    have hrev : ((tableTrace F e₀ fuel).path.map Visit.state).reverse.Pairwise (fun a b => a ≠ b) := by
      rw [← List.map_reverse, tableTrace_path_of_period F L hc, List.map_map, List.pairwise_map]
      apply List.pairwise_iff_getElem.mpr
      intro a b ha hb hab
      rw [List.getElem_range, List.getElem_range]
      intro heq
      have heq' : (tiling (tableSymbols F)).curveGraph.power a e₀ = (tiling (tableSymbols F)).curveGraph.power b e₀ :=
        heq
      have := L.injective a b (by rw [List.length_range] at ha; exact ha) (by rw [List.length_range] at hb; exact hb)
        heq'
      omega
    show List.Pairwise _ _
    exact List.Pairwise.imp (fun h => Ne.symm h) (List.pairwise_reverse.mp hrev)
  refine ⟨hstates, ?_⟩
  have h' : List.Pairwise (fun a b : Visit => a.state ≠ b.state) (tableTrace F e₀ fuel).path :=
    List.pairwise_map.mp hstates
  show List.Pairwise (fun a b : Visit => a ≠ b) _
  exact List.Pairwise.imp (fun hne heq => hne (congrArg Visit.state heq)) h'

/-! ## Closure, the first return, termination -/

/-- **Directed closure**: the trace closes iff some positive iterate within the fuel returns to the initial directed
half-edge. -/
theorem tableTrace_closed_iff (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) :
    (tableTrace F e₀ fuel).outcome = .closed ↔
      ∃ n, 0 < n ∧ n ≤ fuel ∧ (tiling (tableSymbols F)).curveGraph.power n e₀ = e₀ := by
  constructor
  · intro hc
    obtain ⟨v, hv, _, hq⟩ := tableTraceFrom_closed_spec F e₀ fuel e₀ [] hc
    rcases tableTraceFrom_mem_lt F e₀ fuel e₀ [] v hv with h | ⟨k, hk, rfl⟩
    · cases h
    · exact ⟨k + 1, Nat.succ_pos k, hk, hq⟩
  · rintro ⟨n, hn0, hnf, hnp⟩
    obtain ⟨l, ⟨hl, hp⟩, hmin⟩ :=
      exists_least_nat (fun m => 0 < m ∧ (tiling (tableSymbols F)).curveGraph.power m e₀ = e₀) ⟨n, hn0, hnp⟩
    have hle : l ≤ fuel := by
      have : ¬ n < l := fun h => hmin n h ⟨hn0, hnp⟩
      omega
    rw [tableTrace_closed_of_period F (⟨l, hl, hp, hmin⟩ : CurvePeriod (tiling (tableSymbols F)) e₀) hle]

/-- A closed trace has a minimal positive period within its fuel (derived in the proof). -/
theorem tableTrace_period_of_closed (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat)
    (hc : (tableTrace F e₀ fuel).outcome = .closed) :
    ∃ L : CurvePeriod (tiling (tableSymbols F)) e₀, L.length ≤ fuel := by
  obtain ⟨n, hn0, hnf, hnp⟩ := (tableTrace_closed_iff F e₀ fuel).mp hc
  obtain ⟨l, ⟨hl, hp⟩, hmin⟩ :=
    exists_least_nat (fun m => 0 < m ∧ (tiling (tableSymbols F)).curveGraph.power m e₀ = e₀) ⟨n, hn0, hnp⟩
  refine ⟨⟨l, hl, hp, hmin⟩, ?_⟩
  have : ¬ n < l := fun h => hmin n h ⟨hn0, hnp⟩
  show l ≤ fuel
  omega

/-- **Closure is the first positive return** to the initial directed half-edge: the recorded length n is positive,
within the fuel, Qⁿ e₀ = e₀, and no smaller positive iterate returns to e₀. -/
theorem tableTrace_closed_first_return (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat)
    (hc : (tableTrace F e₀ fuel).outcome = .closed) :
    0 < (tableTrace F e₀ fuel).path.length ∧ (tableTrace F e₀ fuel).path.length ≤ fuel ∧
      (tiling (tableSymbols F)).curveGraph.power (tableTrace F e₀ fuel).path.length e₀ = e₀ ∧
      ∀ m, 0 < m → m < (tableTrace F e₀ fuel).path.length →
        (tiling (tableSymbols F)).curveGraph.power m e₀ ≠ e₀ := by
  obtain ⟨L, hL⟩ := tableTrace_period_of_closed F e₀ fuel hc
  rw [tableTrace_length_of_period F L hc]
  exact ⟨L.positive, hL, L.period, fun m hm0 hm => L.not_base_of_lt m hm0 hm⟩

/-- **Termination for every table and base**: from the representation's finite rotor support the component of
`e₀` is finite and has a minimal positive period (both derived in the proof); every fuel beyond it closes. -/
theorem tableTrace_exists_fuel (F : SymbolTable) (e₀ : LatticeHalfEdge) :
    ∃ N, ∀ fuel, N ≤ fuel → (tableTrace F e₀ fuel).outcome = .closed := by
  obtain ⟨L⟩ := exists_curvePeriod (tiling (tableSymbols F)) e₀ (tableSymbols_componentFinite F e₀)
  exact ⟨L.length, fun fuel hf => by rw [tableTrace_closed_of_period F L hf]⟩

/-- **Eventual stability**: beyond some fuel the trace is closed and constant. -/
theorem tableTrace_eventually_stable (F : SymbolTable) (e₀ : LatticeHalfEdge) :
    ∃ N, ∀ fuel, N ≤ fuel →
      (tableTrace F e₀ fuel).outcome = .closed ∧ tableTrace F e₀ fuel = tableTrace F e₀ N := by
  obtain ⟨N, hN⟩ := tableTrace_exists_fuel F e₀
  exact ⟨N, fun fuel hf => ⟨hN fuel hf, tableTrace_stable F e₀ (hN N (Nat.le_refl N)) hf⟩⟩

/-! ## Exhaustion keeps the partial path -/

/-- Without a return to `e₀` within the fuel, the trace records the next `fuel` directed states and is exhausted at
the following one. -/
theorem tableTraceFrom_prefix (F : SymbolTable) (e₀ : LatticeHalfEdge) :
    ∀ (fuel n : Nat) (path : List Visit),
      (∀ k, n < k → k ≤ n + fuel → (tiling (tableSymbols F)).curveGraph.power k e₀ ≠ e₀) →
      tableTraceFrom F e₀ fuel ((tiling (tableSymbols F)).curveGraph.power n e₀) path =
        ⟨.exhausted ((tiling (tableSymbols F)).curveGraph.power (n + fuel) e₀),
          ((orbitSegment (tiling (tableSymbols F)) e₀ n (n + fuel)).map (tableVisit F)).reverse ++ path⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro n path _
    rw [tableTraceFrom_zero, Nat.add_zero, orbitSegment_self]
    rfl
  | succ fuel ih =>
    intro n path hno
    have hnext : (tiling (tableSymbols F)).curveGraph.Q ((tiling (tableSymbols F)).curveGraph.power n e₀) =
        (tiling (tableSymbols F)).curveGraph.power (n + 1) e₀ := rfl
    have hne : (tiling (tableSymbols F)).curveGraph.Q ((tiling (tableSymbols F)).curveGraph.power n e₀) ≠ e₀ := by
      rw [hnext]
      exact hno (n + 1) (by omega) (by omega)
    rw [tableTraceFrom_cont F e₀ fuel _ path hne, hnext,
      ih (n + 1) (tableVisit F ((tiling (tableSymbols F)).curveGraph.power n e₀) :: path)
        (fun k hk1 hk2 => hno k (by omega) (by omega)),
      orbitSegment_cons _ e₀ n (n + (fuel + 1)) (by omega), List.map_cons, List.reverse_cons, List.append_assoc,
      show n + 1 + fuel = n + (fuel + 1) by omega]
    rfl

/-- **An exhausted trace retains its captured partial path**: exactly the first `fuel` directed states with their
tiles, the terminal state being the `fuel`-th iterate. -/
theorem tableTrace_exhausted_eq (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (he : (tableTrace F e₀ fuel).outcome = .exhausted e) :
    tableTrace F e₀ fuel = ⟨.exhausted ((tiling (tableSymbols F)).curveGraph.power fuel e₀),
      ((orbitSegment (tiling (tableSymbols F)) e₀ 0 fuel).map (tableVisit F)).reverse⟩ := by
  have hno : ∀ k, 0 < k → k ≤ fuel → (tiling (tableSymbols F)).curveGraph.power k e₀ ≠ e₀ := by
    intro k hk0 hkf hk
    have hc : (tableTrace F e₀ fuel).outcome = .closed := (tableTrace_closed_iff F e₀ fuel).mpr ⟨k, hk0, hkf, hk⟩
    rw [hc] at he
    cases he
  have h := tableTraceFrom_prefix F e₀ fuel 0 [] (fun k hk0 hkf => hno k hk0 (by omega))
  rw [Nat.zero_add, List.append_nil] at h
  exact h

theorem tableTrace_exhausted_path (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (e : LatticeHalfEdge)
    (he : (tableTrace F e₀ fuel).outcome = .exhausted e) :
    (tableTrace F e₀ fuel).path.reverse =
      (List.range fuel).map (fun k => tableVisit F ((tiling (tableSymbols F)).curveGraph.power k e₀)) := by
  rw [tableTrace_exhausted_eq F e₀ fuel e he]
  show (((orbitSegment (tiling (tableSymbols F)) e₀ 0 fuel).map (tableVisit F)).reverse).reverse = _
  rw [List.reverse_reverse, orbitSegment_zero, List.map_map]
  rfl

/-! ## The origin trace -/

theorem tableOriginTrace_outcome (F : SymbolTable) (fuel : Nat) :
    (tableOriginTrace F fuel).outcome = .closed ∨ ∃ e, (tableOriginTrace F fuel).outcome = .exhausted e :=
  tableTraceFrom_outcome F axisEdge fuel axisEdge []

theorem tableOriginTrace_not_missing (F : SymbolTable) (fuel : Nat) (e : LatticeHalfEdge) :
    (tableOriginTrace F fuel).outcome ≠ .missing e :=
  tableTraceFrom_not_missing F axisEdge fuel axisEdge [] e

/-- Every state of the origin trace is an entry half-edge. -/
theorem tableOriginTrace_entry (F : SymbolTable) (fuel : Nat) (v : Visit) (hv : v ∈ (tableOriginTrace F fuel).path) :
    TruchetOrientation.isEntry v.state = true := by
  rw [tableTrace_entry F axisEdge fuel v hv]
  exact isEntry_axisEdge

theorem tableOriginTrace_exhausted_spec (F : SymbolTable) (fuel : Nat) (e : LatticeHalfEdge)
    (he : (tableOriginTrace F fuel).outcome = .exhausted e) :
    e = itinerary (tableSymbols F) fuel ∧ (tableOriginTrace F fuel).path.length = fuel :=
  tableTrace_exhausted_spec F axisEdge fuel e he

/-- An exhausted origin trace retains the first `fuel` itinerary states with their tiles. -/
theorem tableOriginTrace_exhausted_path (F : SymbolTable) (fuel : Nat) (e : LatticeHalfEdge)
    (he : (tableOriginTrace F fuel).outcome = .exhausted e) :
    (tableOriginTrace F fuel).path.reverse =
      (List.range fuel).map (fun k => tableVisit F (itinerary (tableSymbols F) k)) :=
  tableTrace_exhausted_path F axisEdge fuel e he

end TurmiteLean.Parity
