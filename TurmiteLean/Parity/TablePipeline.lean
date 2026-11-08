import TurmiteLean.Parity.TableLap

/-!
# Effective curve tracing, item 5: the second origin curve from the computed lap

Item 5 of the m6-curve-tracing commission. The same tracer runs on the finite symbol table actually produced by the
lap of item 4 (`tableLapTable`); no separate semantic next-stage field is supplied.

* `TablePipelineOutcome`: `firstIncomplete` (the first origin trace did not close; its partial trace is retained),
  `secondIncomplete` (the first closed and its lap table was formed; the second origin trace, over that table, did not
  close; both traces and the table are retained), `complete` (both closed).
* `tablePipeline F fuel`. **Fuel convention**: the ONE public `fuel` is the budget of BOTH origin traces, verbatim —
  the first over `F`, the second over the computed lap table; no budget is derived from the first trace, and no stage
  consumes a hidden budget.
* On completion the two captured paths, counts and count-one lists describe Γ(σ) and Γ(`lapSymbols σ`) for
  σ = `tableSymbols F` (`tablePipeline_complete_spec`); the incomplete outcomes retain their partial evidence
  (`tablePipeline_firstIncomplete_spec`, `tablePipeline_secondIncomplete_spec`); sufficient fuel exists for the whole
  pipeline (`tablePipeline_exists_fuel`, both minimal periods derived inside the proof) and the result is stable
  thereafter (`tablePipeline_stable`, `tablePipeline_eventually_stable`).
* Extensionality for finite representations decoding to the same symbol field compares paths, counts, lists and
  DECODED updated fields — never the differently indexed tables (`PipelineEquiv`, `tablePipeline_ext`,
  `tablePipeline_ext_complete`).

This milestone generates the first two curve domains required by C2. It does not enumerate companions and does not
construct Π.
-/

namespace TurmiteLean.Parity

/-- **The outcome of the two-curve pipeline.** -/
inductive TablePipelineOutcome where
  /-- The first origin trace did not close within the fuel: its partial trace is retained; nothing else is formed. -/
  | firstIncomplete (trace₁ : ReplayResult)
  /-- The first origin trace closed and its lap table was formed; the second origin trace, over that table, did not
  close within the fuel: its partial trace is retained. -/
  | secondIncomplete (trace₁ : ReplayResult) (next : SymbolTable) (trace₂ : ReplayResult)
  /-- Both origin traces closed: the first trace, the lap table and the second trace. -/
  | complete (trace₁ : ReplayResult) (next : SymbolTable) (trace₂ : ReplayResult)

/-- **The two-curve pipeline.** Fuel convention: the one public `fuel` is the budget of both origin traces, verbatim;
no budget is derived from the first trace and no stage consumes a hidden budget. The `.missing` arm is unreachable
(`tableTraceFrom_not_missing`). -/
def tablePipeline (F : SymbolTable) (fuel : Nat) : TablePipelineOutcome :=
  match tableLap F fuel with
  | .incomplete r₁ => .firstIncomplete r₁
  | .complete r₁ F₁ =>
    match (tableOriginTrace F₁ fuel).outcome with
    | .closed => .complete r₁ F₁ (tableOriginTrace F₁ fuel)
    | .exhausted _ => .secondIncomplete r₁ F₁ (tableOriginTrace F₁ fuel)
    | .missing _ => .secondIncomplete r₁ F₁ (tableOriginTrace F₁ fuel)

theorem tablePipeline_eq_firstIncomplete (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult)
    (h : tableLap F fuel = .incomplete r₁) : tablePipeline F fuel = .firstIncomplete r₁ := by
  delta tablePipeline
  rw [h]

theorem tablePipeline_eq_of_lap (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (h : tableLap F fuel = .complete r₁ F₁) (hc₂ : (tableOriginTrace F₁ fuel).outcome = .closed) :
    tablePipeline F fuel = .complete r₁ F₁ (tableOriginTrace F₁ fuel) := by
  delta tablePipeline
  rw [h]
  dsimp only
  rw [hc₂]

theorem tablePipeline_eq_complete (F : SymbolTable) (fuel : Nat) (hc₁ : (tableOriginTrace F fuel).outcome = .closed)
    (hc₂ : (tableOriginTrace (tableLapTable F (tableOriginTrace F fuel)) fuel).outcome = .closed) :
    tablePipeline F fuel = .complete (tableOriginTrace F fuel) (tableLapTable F (tableOriginTrace F fuel))
      (tableOriginTrace (tableLapTable F (tableOriginTrace F fuel)) fuel) :=
  tablePipeline_eq_of_lap F fuel _ _ (tableLap_eq_complete F fuel hc₁) hc₂

theorem tablePipeline_eq_secondIncomplete (F : SymbolTable) (fuel : Nat)
    (hc₁ : (tableOriginTrace F fuel).outcome = .closed) (e : LatticeHalfEdge)
    (he₂ : (tableOriginTrace (tableLapTable F (tableOriginTrace F fuel)) fuel).outcome = .exhausted e) :
    tablePipeline F fuel = .secondIncomplete (tableOriginTrace F fuel) (tableLapTable F (tableOriginTrace F fuel))
      (tableOriginTrace (tableLapTable F (tableOriginTrace F fuel)) fuel) := by
  delta tablePipeline
  rw [tableLap_eq_complete F fuel hc₁]
  dsimp only
  rw [he₂]

/-- The pipeline completes exactly when both origin traces close. -/
theorem tablePipeline_complete_iff (F : SymbolTable) (fuel : Nat) :
    (∃ r₁ F₁ r₂, tablePipeline F fuel = .complete r₁ F₁ r₂) ↔
      ((tableOriginTrace F fuel).outcome = .closed ∧
        (tableOriginTrace (tableLapTable F (tableOriginTrace F fuel)) fuel).outcome = .closed) := by
  constructor
  · rintro ⟨r₁, F₁, r₂, h⟩
    rcases tableOriginTrace_outcome F fuel with hc₁ | ⟨e, he⟩
    · rcases tableOriginTrace_outcome (tableLapTable F (tableOriginTrace F fuel)) fuel with hc₂ | ⟨e₂, he₂⟩
      · exact ⟨hc₁, hc₂⟩
      · rw [tablePipeline_eq_secondIncomplete F fuel hc₁ e₂ he₂] at h
        cases h
    · rw [tablePipeline_eq_firstIncomplete F fuel _ (tableLap_eq_incomplete F fuel e he)] at h
      cases h
  · rintro ⟨hc₁, hc₂⟩
    exact ⟨_, _, _, tablePipeline_eq_complete F fuel hc₁ hc₂⟩

/-- The components of a complete run. -/
theorem tablePipeline_complete_components (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (h : tablePipeline F fuel = .complete r₁ F₁ r₂) :
    (tableOriginTrace F fuel).outcome = .closed ∧ r₁ = tableOriginTrace F fuel ∧
      F₁ = tableLapTable F (tableOriginTrace F fuel) ∧ r₂ = tableOriginTrace F₁ fuel ∧ r₂.outcome = .closed := by
  obtain ⟨hc₁, hc₂⟩ := (tablePipeline_complete_iff F fuel).mp ⟨r₁, F₁, r₂, h⟩
  rw [tablePipeline_eq_complete F fuel hc₁ hc₂] at h
  cases h
  exact ⟨hc₁, rfl, rfl, rfl, hc₂⟩

/-- **On completion the two traces describe Γ(σ) and Γ(lapSymbols σ)**, and the computed table decodes to
`lapSymbols σ`. -/
theorem tablePipeline_complete_spec (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (h : tablePipeline F fuel = .complete r₁ F₁ r₂) :
    DescribesOrigin (tableSymbols F) r₁ ∧ tableSymbols F₁ = lapSymbols (tableSymbols F) ∧
      DescribesOrigin (lapSymbols (tableSymbols F)) r₂ := by
  obtain ⟨hc₁, rfl, rfl, rfl, hc₂⟩ := tablePipeline_complete_components F fuel r₁ F₁ r₂ h
  have hσ := tableLapTable_symbols F fuel hc₁
  exact ⟨tableOriginTrace_describes F fuel hc₁, hσ, describesOrigin_congr hσ (tableOriginTrace_describes _ fuel hc₂)⟩

/-- **An incomplete first trace** is propagated with its partial evidence: the exhausted outcome, its terminal state
and exactly the first `fuel` itinerary states. -/
theorem tablePipeline_firstIncomplete_spec (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult)
    (h : tablePipeline F fuel = .firstIncomplete r₁) :
    r₁ = tableOriginTrace F fuel ∧ ∃ e, r₁.outcome = .exhausted e ∧ e = itinerary (tableSymbols F) fuel ∧
      r₁.path.length = fuel ∧
      r₁.path.reverse = (List.range fuel).map (fun k => tableVisit F (itinerary (tableSymbols F) k)) := by
  rcases tableOriginTrace_outcome F fuel with hc₁ | ⟨e, he⟩
  · rcases tableOriginTrace_outcome (tableLapTable F (tableOriginTrace F fuel)) fuel with hc₂ | ⟨e₂, he₂⟩
    · rw [tablePipeline_eq_complete F fuel hc₁ hc₂] at h
      cases h
    · rw [tablePipeline_eq_secondIncomplete F fuel hc₁ e₂ he₂] at h
      cases h
  · rw [tablePipeline_eq_firstIncomplete F fuel _ (tableLap_eq_incomplete F fuel e he)] at h
    cases h
    obtain ⟨h1, h2⟩ := tableOriginTrace_exhausted_spec F fuel e he
    exact ⟨rfl, e, he, h1, h2, tableOriginTrace_exhausted_path F fuel e he⟩

/-- **An incomplete second trace**: the first trace describes Γ(σ), the table decodes to `lapSymbols σ`, and the
second trace is the exhausted origin trace of that table, with its partial evidence. -/
theorem tablePipeline_secondIncomplete_spec (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (h : tablePipeline F fuel = .secondIncomplete r₁ F₁ r₂) :
    DescribesOrigin (tableSymbols F) r₁ ∧ tableSymbols F₁ = lapSymbols (tableSymbols F) ∧
      r₁ = tableOriginTrace F fuel ∧ F₁ = tableLapTable F r₁ ∧ r₂ = tableOriginTrace F₁ fuel ∧
      ∃ e, r₂.outcome = .exhausted e ∧ e = itinerary (tableSymbols F₁) fuel ∧ r₂.path.length = fuel ∧
        r₂.path.reverse = (List.range fuel).map (fun k => tableVisit F₁ (itinerary (tableSymbols F₁) k)) := by
  rcases tableOriginTrace_outcome F fuel with hc₁ | ⟨e, he⟩
  · rcases tableOriginTrace_outcome (tableLapTable F (tableOriginTrace F fuel)) fuel with hc₂ | ⟨e₂, he₂⟩
    · rw [tablePipeline_eq_complete F fuel hc₁ hc₂] at h
      cases h
    · rw [tablePipeline_eq_secondIncomplete F fuel hc₁ e₂ he₂] at h
      cases h
      obtain ⟨h1, h2⟩ := tableOriginTrace_exhausted_spec _ fuel e₂ he₂
      exact ⟨tableOriginTrace_describes F fuel hc₁, tableLapTable_symbols F fuel hc₁, rfl, rfl, rfl, e₂, he₂, h1, h2,
        tableOriginTrace_exhausted_path _ fuel e₂ he₂⟩
  · rw [tablePipeline_eq_firstIncomplete F fuel _ (tableLap_eq_incomplete F fuel e he)] at h
    cases h

/-- **Sufficient fuel exists for the whole pipeline**: the minimal periods of Γ(σ) and of Γ(lapSymbols σ) are derived
inside the proof (finite rotor support of the representation, preserved by the lap); every fuel beyond both
completes. -/
theorem tablePipeline_exists_fuel (F : SymbolTable) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ r₁ F₁ r₂, tablePipeline F fuel = .complete r₁ F₁ r₂ := by
  obtain ⟨lap₁⟩ := exists_lap (tableSymbols_finiteOrigin F)
  obtain ⟨lap₂⟩ := exists_lap (finiteOrigin_of_finiteRotorSupport
    (finiteRotorSupport_lap (tableSymbols F) (tableSymbols_finiteRotorSupport F)))
  refine ⟨max lap₁.length lap₂.length, fun fuel hf => ?_⟩
  have hc₁ : (tableOriginTrace F fuel).outcome = .closed :=
    tableOriginTrace_closed_of_lap F rfl lap₁ (Nat.le_trans (Nat.le_max_left _ _) hf)
  have hc₂ : (tableOriginTrace (tableLapTable F (tableOriginTrace F fuel)) fuel).outcome = .closed :=
    tableOriginTrace_closed_of_lap _ (tableLapTable_symbols F fuel hc₁) lap₂ (Nat.le_trans (Nat.le_max_right _ _) hf)
  exact ⟨_, _, _, tablePipeline_eq_complete F fuel hc₁ hc₂⟩

/-- **Stability**: a complete run is reproduced verbatim at any larger fuel. -/
theorem tablePipeline_stable (F : SymbolTable) {fuel fuel' : Nat} {r₁ : ReplayResult} {F₁ : SymbolTable}
    {r₂ : ReplayResult} (h : tablePipeline F fuel = .complete r₁ F₁ r₂) (hle : fuel ≤ fuel') :
    tablePipeline F fuel' = .complete r₁ F₁ r₂ := by
  obtain ⟨hc₁, rfl, rfl, rfl, hc₂⟩ := tablePipeline_complete_components F fuel r₁ F₁ r₂ h
  have hs₁ : tableOriginTrace F fuel' = tableOriginTrace F fuel := tableOriginTrace_stable F hc₁ hle
  have hs₂ := tableOriginTrace_stable (tableLapTable F (tableOriginTrace F fuel)) hc₂ hle
  have hc₁' : (tableOriginTrace F fuel').outcome = .closed := by
    rw [hs₁]
    exact hc₁
  have hc₂' : (tableOriginTrace (tableLapTable F (tableOriginTrace F fuel')) fuel').outcome = .closed := by
    rw [hs₁, hs₂]
    exact hc₂
  rw [tablePipeline_eq_complete F fuel' hc₁' hc₂', hs₁, hs₂]

/-- **Eventual stability** of the whole pipeline. -/
theorem tablePipeline_eventually_stable (F : SymbolTable) :
    ∃ N, ∀ fuel, N ≤ fuel →
      tablePipeline F fuel = tablePipeline F N ∧ ∃ r₁ F₁ r₂, tablePipeline F N = .complete r₁ F₁ r₂ := by
  obtain ⟨N, hN⟩ := tablePipeline_exists_fuel F
  obtain ⟨r₁, F₁, r₂, h⟩ := hN N (Nat.le_refl N)
  exact ⟨N, fun fuel hf => ⟨(tablePipeline_stable F h hf).trans h.symm, r₁, F₁, r₂, h⟩⟩

/-! ## Extensionality for decode-equal tables -/

/-- **Equivalence of two pipeline outcomes**: the same constructor, equal recorded results (paths, outcomes, hence
counts, lists and arcs), and equal DECODED next tables (the tables themselves may be indexed differently). -/
def PipelineEquiv : TablePipelineOutcome → TablePipelineOutcome → Prop
  | .firstIncomplete r₁, .firstIncomplete r₁' => r₁ = r₁'
  | .secondIncomplete r₁ F₁ r₂, .secondIncomplete r₁' F₁' r₂' =>
    r₁ = r₁' ∧ tableSymbols F₁ = tableSymbols F₁' ∧ r₂ = r₂'
  | .complete r₁ F₁ r₂, .complete r₁' F₁' r₂' => r₁ = r₁' ∧ tableSymbols F₁ = tableSymbols F₁' ∧ r₂ = r₂'
  | _, _ => False

/-- **Extensionality**: finite representations decoding to the same symbol field give equivalent pipelines. -/
theorem tablePipeline_ext (F G : SymbolTable) (h : ∀ x, tableSymbols F x = tableSymbols G x) (fuel : Nat) :
    PipelineEquiv (tablePipeline F fuel) (tablePipeline G fuel) := by
  have h₁ : tableOriginTrace F fuel = tableOriginTrace G fuel := tableTrace_ext F G h axisEdge fuel
  have hn : ∀ x, tableSymbols (tableLapTable F (tableOriginTrace F fuel)) x =
      tableSymbols (tableLapTable G (tableOriginTrace G fuel)) x := by
    intro x
    rw [← h₁]
    exact tableLapTable_congr h _ x
  have h₂ : tableOriginTrace (tableLapTable F (tableOriginTrace F fuel)) fuel =
      tableOriginTrace (tableLapTable G (tableOriginTrace G fuel)) fuel :=
    tableTrace_ext _ _ hn axisEdge fuel
  rcases tableOriginTrace_outcome F fuel with hc₁ | ⟨e, he⟩
  · have hc₁' : (tableOriginTrace G fuel).outcome = .closed := by
      rw [← h₁]
      exact hc₁
    rcases tableOriginTrace_outcome (tableLapTable F (tableOriginTrace F fuel)) fuel with hc₂ | ⟨e₂, he₂⟩
    · have hc₂' : (tableOriginTrace (tableLapTable G (tableOriginTrace G fuel)) fuel).outcome = .closed := by
        rw [← h₂]
        exact hc₂
      rw [tablePipeline_eq_complete F fuel hc₁ hc₂, tablePipeline_eq_complete G fuel hc₁' hc₂']
      exact ⟨h₁, funext hn, h₂⟩
    · have he₂' : (tableOriginTrace (tableLapTable G (tableOriginTrace G fuel)) fuel).outcome = .exhausted e₂ := by
        rw [← h₂]
        exact he₂
      rw [tablePipeline_eq_secondIncomplete F fuel hc₁ e₂ he₂, tablePipeline_eq_secondIncomplete G fuel hc₁' e₂ he₂']
      exact ⟨h₁, funext hn, h₂⟩
  · have he' : (tableOriginTrace G fuel).outcome = .exhausted e := by
      rw [← h₁]
      exact he
    rw [tablePipeline_eq_firstIncomplete F fuel _ (tableLap_eq_incomplete F fuel e he),
      tablePipeline_eq_firstIncomplete G fuel _ (tableLap_eq_incomplete G fuel e he')]
    exact h₁

/-- **A complete run transfers**: a decode-equal table completes with the same two traces (paths, counts, count-one
lists, arcs) and a next table with the same decoded field. -/
theorem tablePipeline_ext_complete (F G : SymbolTable) (h : ∀ x, tableSymbols F x = tableSymbols G x) (fuel : Nat)
    (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult) (hF : tablePipeline F fuel = .complete r₁ F₁ r₂) :
    ∃ G₁, tablePipeline G fuel = .complete r₁ G₁ r₂ ∧ tableSymbols G₁ = tableSymbols F₁ := by
  have he := tablePipeline_ext F G h fuel
  rw [hF] at he
  cases hG : tablePipeline G fuel with
  | firstIncomplete r₁' =>
    rw [hG] at he
    exact (he : False).elim
  | secondIncomplete r₁' G₁ r₂' =>
    rw [hG] at he
    exact (he : False).elim
  | complete r₁' G₁ r₂' =>
    rw [hG] at he
    obtain ⟨e1, e2, e3⟩ := (he : r₁ = r₁' ∧ tableSymbols F₁ = tableSymbols G₁ ∧ r₂ = r₂')
    exact ⟨G₁, by rw [e1, e3], e2.symm⟩

end TurmiteLean.Parity
