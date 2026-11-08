import TurmiteLean.Parity.TableTraceCorrespondence

/-!
# Effective curve tracing, item 4: the first lap as finite symbol data

Item 4 of the m6-curve-tracing commission.

* `tableLapCover F r`: an explicit finite support cover for the result — the input cover together with the traced
  cells, duplicate-free (`mem_tableLapCover`, `tableLapCover_nodup`).
* `tableLapTable F r`: on that cover, each cell's decoded symbol advanced by its captured pass count (mod 4).
  `tableLapTable_symbols_apply` holds for ANY recorded result and EVERY cell — off both lists the decoded symbol is
  blank and the pass count is zero — and `tableLapTable_symbols` is the full-field equality after a closed origin
  trace: decoding the new table gives `lapSymbols` of the decoded input on every cell, cells outside both lists
  included (`tableLapTable_symbols_eq`, `tableLapTable_symbols_of_not_mem`).
* `tableExchanged F r x`: the exchange decision, a decided equality of rotors computed from the known symbol and the
  computed count; after a closed origin trace it agrees with the semantic `Exchanged` (`tableExchanged_iff`), and
  with the exchange rule on the counts (`tableExchanged_iff_counts`); `tableExchangedList` lists the exchanged traced
  cells, exactly the exchanged cells (`tableExchangedList_iff`), duplicate-free. No classical decision of `Exchanged`
  enters the computation.
* `tableLap F fuel`: the lap is formed ONLY after the origin trace closes (`tableLap_eq_complete`); an incomplete
  trace is not treated as a lap — its explicit outcome is propagated with the partial evidence retained
  (`tableLap_eq_incomplete`, `tableLap_incomplete_spec`: the exhausted outcome, its terminal state, the `fuel`
  recorded visits, exactly the first `fuel` itinerary states). The `.missing` arm of the match is unreachable
  (`tableTraceFrom_not_missing`), present because the reviewed outcome type has that constructor.

This is the correctness of the FROZEN-lap transformation σ ↦ `lapSymbols σ` computed on finite symbol data. The
physical realisation of one walker lap (the reviewed `one_lap_realisation`) needs `FiniteOrigin σ` (which holds for
every table, `tableSymbols_finiteOrigin`) AND `H1 σ`, which an arbitrary table need not satisfy; it is not claimed
here. The result table has finite rotor support by `tableSymbols_finiteRotorSupport` applied to it.
-/

namespace TurmiteLean.Parity

/-- **The support cover after the lap**: the input cover together with the traced cells, duplicate-free. -/
def tableLapCover (F : SymbolTable) (r : ReplayResult) : List Cell := dedupCells (F.cover ++ traceCells r)

/-- **The lap as finite symbol data**: each listed cell's decoded symbol advanced by its captured pass count. -/
def tableLapTable (F : SymbolTable) (r : ReplayResult) : SymbolTable where
  cover := tableLapCover F r
  entry := fun y => tableSymbols F y.val + increment (tracePassCount r y.val)

theorem tableLapTable_cover (F : SymbolTable) (r : ReplayResult) : (tableLapTable F r).cover = tableLapCover F r :=
  rfl

theorem mem_tableLapCover (F : SymbolTable) (r : ReplayResult) (x : Cell) :
    x ∈ tableLapCover F r ↔ x ∈ F.cover ∨ x ∈ traceCells r := by
  show x ∈ dedupCells (F.cover ++ traceCells r) ↔ _
  rw [mem_dedupCells, List.mem_append]

theorem tableLapCover_nodup (F : SymbolTable) (r : ReplayResult) : (tableLapCover F r).Nodup := dedupCells_nodup _

/-- **The decoded lap table, on every cell and for any recorded result.** -/
theorem tableLapTable_symbols_apply (F : SymbolTable) (r : ReplayResult) (x : Cell) :
    tableSymbols (tableLapTable F r) x = tableSymbols F x + increment (tracePassCount r x) := by
  by_cases hx : x ∈ tableLapCover F r
  · rw [tableSymbols_of_mem (tableLapTable F r) x hx]
    rfl
  · have h1 : x ∉ F.cover := fun h => hx ((mem_tableLapCover F r x).mpr (Or.inl h))
    have h2 : x ∉ traceCells r := fun h => hx ((mem_tableLapCover F r x).mpr (Or.inr h))
    rw [tableSymbols_of_not_mem (tableLapTable F r) x hx, tableSymbols_of_not_mem F x h1,
      tracePassCount_eq_zero r x h2, add_increment_zero]

/-- Outside both lists the decoded lap table is blank. -/
theorem tableLapTable_symbols_of_not_mem (F : SymbolTable) (r : ReplayResult) (x : Cell) (h1 : x ∉ F.cover)
    (h2 : x ∉ traceCells r) : tableSymbols (tableLapTable F r) x = blank x := by
  rw [tableLapTable_symbols_apply, tableSymbols_of_not_mem F x h1, tracePassCount_eq_zero r x h2, add_increment_zero]

/-- The decoded lap table depends on the decoded input only. -/
theorem tableLapTable_congr {F G : SymbolTable} (h : ∀ x, tableSymbols F x = tableSymbols G x) (r : ReplayResult)
    (x : Cell) : tableSymbols (tableLapTable F r) x = tableSymbols (tableLapTable G r) x := by
  rw [tableLapTable_symbols_apply, tableLapTable_symbols_apply, h x]

/-- **Full-field equality after the lap**: after a closed origin trace, the decoded lap table is `lapSymbols` of the
decoded input — an equality of symbol fields, on every cell. -/
theorem tableLapTable_symbols (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed) :
    tableSymbols (tableLapTable F (tableOriginTrace F fuel)) = lapSymbols (tableSymbols F) := by
  funext x
  show tableSymbols (tableLapTable F (tableOriginTrace F fuel)) x =
    tableSymbols F x + increment (visitCount (tableSymbols F) x)
  rw [tableLapTable_symbols_apply, tableOriginTrace_passCount F fuel hc x]

theorem tableLapTable_symbols_eq (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) : tableSymbols (tableLapTable F (tableOriginTrace F fuel)) x = lapSymbols (tableSymbols F) x :=
  congrFun (tableLapTable_symbols F fuel hc) x

/-! ## The exchange decision -/

/-- **The exchange decision**, from the known symbol and the computed count: the rotor changes. -/
def tableExchanged (F : SymbolTable) (r : ReplayResult) (x : Cell) : Bool :=
  decide (rotorOf (tableSymbols F x + increment (tracePassCount r x)) ≠ rotorOf (tableSymbols F x))

/-- **The decision agrees with `Exchanged`** after a closed origin trace. -/
theorem tableExchanged_iff (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) : tableExchanged F (tableOriginTrace F fuel) x = true ↔ Exchanged (tableSymbols F) x := by
  show decide (rotorOf (tableSymbols F x + increment (tracePassCount (tableOriginTrace F fuel) x)) ≠
      rotorOf (tableSymbols F x)) = true ↔
    rotorOf (tableSymbols F x + increment (visitCount (tableSymbols F) x)) ≠ rotorOf (tableSymbols F x)
  rw [tableOriginTrace_passCount F fuel hc x, decide_eq_true_iff]

/-- The decision follows the exchange rule on the computed counts (the reviewed `exchanged_iff`). -/
theorem tableExchanged_iff_counts (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) :
    tableExchanged F (tableOriginTrace F fuel) x = true ↔
      (tracePassCount (tableOriginTrace F fuel) x = 1 ∧ parity (tableSymbols F x) = 1) ∨
        tracePassCount (tableOriginTrace F fuel) x = 2 := by
  rw [tableExchanged_iff F fuel hc x, exchanged_iff, tableOriginTrace_passCount F fuel hc x]

/-- The exchanged traced cells. -/
def tableExchangedList (F : SymbolTable) (r : ReplayResult) : List Cell := (traceCells r).filter (tableExchanged F r)

/-- After a closed origin trace the list is exactly the exchanged cells. -/
theorem tableExchangedList_iff (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) : x ∈ tableExchangedList F (tableOriginTrace F fuel) ↔ Exchanged (tableSymbols F) x := by
  show x ∈ (traceCells (tableOriginTrace F fuel)).filter (tableExchanged F (tableOriginTrace F fuel)) ↔ _
  rw [List.mem_filter, tableExchanged_iff F fuel hc x, tableOriginTrace_cells F fuel hc x]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.pos_of_ne_zero (fun h0 => not_exchanged_of_zero _ x h0 h), h⟩

theorem tableExchangedList_nodup (F : SymbolTable) (r : ReplayResult) : (tableExchangedList F r).Nodup :=
  List.Nodup.sublist List.filter_sublist (traceCells_nodup r)

/-! ## The lap outcome -/

/-- **The outcome of the lap construction.** -/
inductive TableLapOutcome where
  /-- The origin trace did not close within the fuel: the partial trace is retained and no lap table is formed. -/
  | incomplete (trace : ReplayResult)
  /-- The origin trace closed: the closed trace and the lap table computed from its pass counts. -/
  | complete (trace : ReplayResult) (next : SymbolTable)

/-- **The first lap from finite symbol data**: the lap table is formed only when the origin trace closes; otherwise
the incomplete trace is propagated. The `.missing` arm is unreachable for the total table (`tableTraceFrom_not_missing`)
and is present only because the reviewed outcome type has that constructor. -/
def tableLap (F : SymbolTable) (fuel : Nat) : TableLapOutcome :=
  match (tableOriginTrace F fuel).outcome with
  | .closed => .complete (tableOriginTrace F fuel) (tableLapTable F (tableOriginTrace F fuel))
  | .exhausted _ => .incomplete (tableOriginTrace F fuel)
  | .missing _ => .incomplete (tableOriginTrace F fuel)

theorem tableLap_eq_complete (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed) :
    tableLap F fuel = .complete (tableOriginTrace F fuel) (tableLapTable F (tableOriginTrace F fuel)) := by
  delta tableLap
  rw [hc]

theorem tableLap_eq_incomplete (F : SymbolTable) (fuel : Nat) (e : LatticeHalfEdge)
    (he : (tableOriginTrace F fuel).outcome = .exhausted e) :
    tableLap F fuel = .incomplete (tableOriginTrace F fuel) := by
  delta tableLap
  rw [he]

/-- The lap is complete exactly when the origin trace closes. -/
theorem tableLap_complete_iff (F : SymbolTable) (fuel : Nat) :
    (∃ r F', tableLap F fuel = .complete r F') ↔ (tableOriginTrace F fuel).outcome = .closed := by
  constructor
  · rintro ⟨r, F', h⟩
    rcases tableOriginTrace_outcome F fuel with hc | ⟨e, he⟩
    · exact hc
    · rw [tableLap_eq_incomplete F fuel e he] at h
      cases h
  · intro hc
    exact ⟨_, _, tableLap_eq_complete F fuel hc⟩

theorem tableLap_eq_complete_iff (F : SymbolTable) (fuel : Nat) (r : ReplayResult) (F' : SymbolTable) :
    tableLap F fuel = .complete r F' ↔
      ((tableOriginTrace F fuel).outcome = .closed ∧ r = tableOriginTrace F fuel ∧
        F' = tableLapTable F (tableOriginTrace F fuel)) := by
  constructor
  · intro h
    have hc := (tableLap_complete_iff F fuel).mp ⟨r, F', h⟩
    rw [tableLap_eq_complete F fuel hc] at h
    cases h
    exact ⟨hc, rfl, rfl⟩
  · rintro ⟨hc, rfl, rfl⟩
    exact tableLap_eq_complete F fuel hc

/-- **Incomplete-lap propagation**: an incomplete lap carries the exhausted origin trace, with its terminal state and
its partial path — exactly the first `fuel` itinerary states with their tiles. -/
theorem tableLap_incomplete_spec (F : SymbolTable) (fuel : Nat) (r : ReplayResult)
    (h : tableLap F fuel = .incomplete r) :
    r = tableOriginTrace F fuel ∧ ∃ e, r.outcome = .exhausted e ∧ e = itinerary (tableSymbols F) fuel ∧
      r.path.length = fuel ∧
      r.path.reverse = (List.range fuel).map (fun k => tableVisit F (itinerary (tableSymbols F) k)) := by
  rcases tableOriginTrace_outcome F fuel with hc | ⟨e, he⟩
  · rw [tableLap_eq_complete F fuel hc] at h
    cases h
  · rw [tableLap_eq_incomplete F fuel e he] at h
    cases h
    obtain ⟨h1, h2⟩ := tableOriginTrace_exhausted_spec F fuel e he
    exact ⟨rfl, e, he, h1, h2, tableOriginTrace_exhausted_path F fuel e he⟩

/-- **A complete lap**: its trace describes Γ of the decoded input, its table decodes to `lapSymbols`, and its
exchange decisions are `Exchanged`. -/
theorem tableLap_complete_spec (F : SymbolTable) (fuel : Nat) (r : ReplayResult) (F' : SymbolTable)
    (h : tableLap F fuel = .complete r F') :
    DescribesOrigin (tableSymbols F) r ∧ tableSymbols F' = lapSymbols (tableSymbols F) ∧
      (∀ x : Cell, tableExchanged F r x = true ↔ Exchanged (tableSymbols F) x) := by
  obtain ⟨hc, rfl, rfl⟩ := (tableLap_eq_complete_iff F fuel r F').mp h
  exact ⟨tableOriginTrace_describes F fuel hc, tableLapTable_symbols F fuel hc, tableExchanged_iff F fuel hc⟩

end TurmiteLean.Parity
